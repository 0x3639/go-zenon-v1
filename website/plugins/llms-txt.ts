import fs from 'node:fs/promises';
import path from 'node:path';
import type {LoadContext, Plugin} from '@docusaurus/types';

interface SectionSpec {
  heading: string;
  items: string[];
}

interface ParsedDoc {
  id: string;
  title: string;
  description: string;
  body: string;
  htmlUrl: string;
  mdUrl: string;
  relMdPath: string;
}

const SECTIONS: SectionSpec[] = [
  {
    heading: 'Overview',
    items: ['intro'],
  },
  {
    heading: 'Getting Started',
    items: [
      'getting-started/installation',
      'getting-started/running-a-node',
      'getting-started/pillar-validator',
    ],
  },
  {
    heading: 'Architecture',
    items: [
      'architecture/package-dag',
      'architecture/storage-and-pipeline',
      'architecture/concurrency-and-ownership',
      'architecture/p2p-sporks-and-consensus',
    ],
  },
  {
    heading: 'Reference',
    items: [
      'reference/json-rpc-api',
      'reference/embedded-contracts',
      'reference/cli-and-config',
    ],
  },
  {
    heading: 'Developers',
    items: ['developers/go-zenon-v1-vs-zenon-rs-architecture'],
  },
  {
    heading: 'Verification & Testing',
    items: [
      'verification/bend-formal-verification',
      'verification/mixed-testnet-fuzzing',
    ],
  },
];

function stripQuotes(val: string): string {
  const trimmed = val.trim();
  if (
    (trimmed.startsWith('"') && trimmed.endsWith('"')) ||
    (trimmed.startsWith("'") && trimmed.endsWith("'"))
  ) {
    return trimmed.slice(1, -1);
  }
  return trimmed;
}

function parseFrontmatter(raw: string): {
  meta: Record<string, string>;
  body: string;
} {
  const normalized = raw.replace(/\r\n/g, '\n');
  if (!normalized.startsWith('---\n')) {
    return {meta: {}, body: normalized.trim()};
  }
  const endIdx = normalized.indexOf('\n---\n', 4);
  if (endIdx === -1) {
    return {meta: {}, body: normalized.trim()};
  }
  const fmBlock = normalized.slice(4, endIdx);
  const body = normalized.slice(endIdx + 5).trim();
  const meta: Record<string, string> = {};
  for (const line of fmBlock.split('\n')) {
    const colon = line.indexOf(':');
    if (colon <= 0) {
      continue;
    }
    const key = line.slice(0, colon).trim();
    const val = stripQuotes(line.slice(colon + 1));
    if (key) {
      meta[key] = val;
    }
  }
  return {meta, body};
}

/**
 * Converts Docusaurus admonition blocks (:::tip, :::warning, :::info, :::note,
 * :::caution, :::danger) into clean standard Markdown blockquotes while leaving
 * fenced code blocks untouched.
 */
function convertAdmonitions(markdown: string): string {
  const lines = markdown.split('\n');
  const out: string[] = [];
  let inFence = false;
  let fenceChar = '';
  let inAdmonition = false;
  let admonitionHeaderPending = false;
  let admonitionLabel = '';

  for (const line of lines) {
    const fenceMatch = line.match(/^\s*(```+|~~~+)/);
    if (fenceMatch) {
      const marker = fenceMatch[1][0];
      if (!inFence) {
        inFence = true;
        fenceChar = marker;
      } else if (marker === fenceChar) {
        inFence = false;
        fenceChar = '';
      }
      out.push(inAdmonition ? `> ${line}` : line);
      continue;
    }

    if (!inFence) {
      const openMatch = line.match(
        /^:::(tip|info|note|warning|caution|danger)(?:\s+(.*))?$/i,
      );
      if (openMatch && !inAdmonition) {
        inAdmonition = true;
        const kind = openMatch[1].toUpperCase();
        const customTitle = openMatch[2]?.trim();
        admonitionLabel = customTitle ? `${kind} — ${customTitle}` : kind;
        admonitionHeaderPending = true;
        continue;
      }
      if (inAdmonition && line.trim() === ':::') {
        inAdmonition = false;
        admonitionHeaderPending = false;
        continue;
      }
    }

    if (inAdmonition) {
      if (admonitionHeaderPending) {
        if (line.trim() === '') {
          continue;
        }
        out.push(`> **${admonitionLabel}:** ${line}`);
        admonitionHeaderPending = false;
      } else if (line.trim() === '') {
        out.push('>');
      } else {
        out.push(`> ${line}`);
      }
    } else {
      out.push(line);
    }
  }

  return out.join('\n').trim();
}

/**
 * Rewrites internal doc links (./foo, ../bar/baz, /docs/...) into absolute .md
 * URLs outside fenced code blocks so LLM clients navigating raw Markdown stay
 * in clean Markdown instead of fetching HTML pages.
 */
function rewriteInternalDocLinks(
  markdown: string,
  docId: string,
  siteBaseUrl: string,
  knownIds: Set<string>,
): string {
  const docDir = path.posix.dirname(docId);
  const lines = markdown.split('\n');
  const out: string[] = [];
  let inFence = false;
  let fenceChar = '';

  for (const line of lines) {
    const fenceMatch = line.match(/^\s*(```+|~~~+)/);
    if (fenceMatch) {
      const marker = fenceMatch[1][0];
      if (!inFence) {
        inFence = true;
        fenceChar = marker;
      } else if (marker === fenceChar) {
        inFence = false;
        fenceChar = '';
      }
      out.push(line);
      continue;
    }

    if (inFence) {
      out.push(line);
      continue;
    }

    const rewritten = line.replace(
      /(\[[^\]]+\]\()([^)\s]+)(\))/g,
      (full, prefix: string, href: string, suffix: string) => {
        if (
          href.startsWith('http://') ||
          href.startsWith('https://') ||
          href.startsWith('mailto:') ||
          href.startsWith('#')
        ) {
          return full;
        }
        const [rawPath, hashPart] = href.split('#');
        const anchor = hashPart ? `#${hashPart}` : '';
        let candidateId = '';
        if (rawPath.startsWith('/docs/')) {
          candidateId = rawPath.slice('/docs/'.length).replace(/\.mdx?$/, '');
        } else if (rawPath.startsWith('./') || rawPath.startsWith('../')) {
          const joined = path.posix.normalize(
            docDir === '.' ? rawPath : path.posix.join(docDir, rawPath),
          );
          candidateId = joined.replace(/\.mdx?$/, '');
        }
        if (candidateId && knownIds.has(candidateId)) {
          return `${prefix}${siteBaseUrl}/docs/${candidateId}.md${anchor}${suffix}`;
        }
        return full;
      },
    );
    out.push(rewritten);
  }

  return out.join('\n');
}

async function listMarkdownFiles(dir: string, root: string): Promise<string[]> {
  const entries = await fs.readdir(dir, {withFileTypes: true});
  const ids: string[] = [];
  for (const entry of entries) {
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      ids.push(...(await listMarkdownFiles(full, root)));
    } else if (entry.isFile() && /\.(md|mdx)$/i.test(entry.name)) {
      const rel = path
        .relative(root, full)
        .replace(/\\/g, '/')
        .replace(/\.(md|mdx)$/i, '');
      ids.push(rel);
    }
  }
  return ids.sort();
}

export default function llmsTxtPlugin(context: LoadContext): Plugin<void> {
  return {
    name: 'go-zenon-v1-llms-txt',

    async postBuild({outDir, siteConfig}) {
      const docsRoot = path.join(context.siteDir, 'docs');
      const origin = siteConfig.url.replace(/\/+$/, '');
      const basePath = siteConfig.baseUrl.replace(/\/+$/, '');
      const siteBaseUrl = `${origin}${basePath}`;

      const discoveredIds = await listMarkdownFiles(docsRoot, docsRoot);
      const knownIds = new Set(discoveredIds);

      const listedIds = new Set(SECTIONS.flatMap((s) => s.items));
      const unlistedIds = discoveredIds.filter((id) => !listedIds.has(id));
      const effectiveSections: SectionSpec[] =
        unlistedIds.length > 0
          ? [...SECTIONS, {heading: 'Additional Documentation', items: unlistedIds}]
          : SECTIONS;

      const parsedById = new Map<string, ParsedDoc>();

      for (const id of discoveredIds) {
        const mdPath = path.join(docsRoot, `${id}.md`);
        const raw = await fs.readFile(mdPath, 'utf8');
        const {meta, body} = parseFrontmatter(raw);
        const h1Match = body.match(/^#\s+(.+)$/m);
        const title =
          meta.title ||
          (h1Match ? h1Match[1].replace(/`/g, '').trim() : id);
        const description = meta.description || '';
        const cleanBody = rewriteInternalDocLinks(
          convertAdmonitions(body),
          id,
          siteBaseUrl,
          knownIds,
        );
        const htmlUrl = `${siteBaseUrl}/docs/${id}`;
        const mdUrl = `${siteBaseUrl}/docs/${id}.md`;
        const relMdPath = path.join('docs', `${id}.md`);

        parsedById.set(id, {
          id,
          title,
          description,
          body: cleanBody,
          htmlUrl,
          mdUrl,
          relMdPath,
        });

        // Write clean per-page Markdown mirror at build/docs/<id>.md
        const outMdFile = path.join(outDir, relMdPath);
        await fs.mkdir(path.dirname(outMdFile), {recursive: true});
        const pageHeader = [
          '<!--',
          `Source: ${htmlUrl}`,
          `Markdown: ${mdUrl}`,
          `LLM Index: ${siteBaseUrl}/llms.txt`,
          `Full Corpus: ${siteBaseUrl}/llms-full.txt`,
          '-->',
          '',
        ].join('\n');
        await fs.writeFile(outMdFile, `${pageHeader}${cleanBody}\n`, 'utf8');
      }

      // Build spec-compliant /llms.txt (https://llmstxt.org/)
      const llmsLines: string[] = [
        `# ${siteConfig.title}`,
        '',
        `> ${siteConfig.tagline} This documentation site exposes clean per-page Markdown mirrors (\`<page-url>.md\`) and a single-file corpus (\`llms-full.txt\`) for AI coding agents, RAG pipelines, and direct LLM ingestion.`,
        '',
        '## Full Documentation Corpus',
        '',
        `- [Complete Documentation (Single-File Markdown)](${siteBaseUrl}/llms-full.txt): All ${discoveredIds.length} documentation pages concatenated in reading order with clean Markdown (zero HTML/JSX).`,
        `- [Documentation Home (HTML)](${siteBaseUrl}/): Interactive site styled after Syrius.`,
        '',
      ];

      for (const section of effectiveSections) {
        llmsLines.push(`## ${section.heading}`, '');
        for (const id of section.items) {
          const doc = parsedById.get(id);
          if (!doc) {
            throw new Error(
              `[llms-txt] Sidebar doc '${id}' not found under ${docsRoot}`,
            );
          }
          const descSuffix = doc.description ? `: ${doc.description}` : '';
          llmsLines.push(`- [${doc.title}](${doc.mdUrl})${descSuffix}`);
        }
        llmsLines.push('');
      }

      llmsLines.push(
        '## Optional',
        '',
        '- [GitHub Repository (0x3639/go-zenon-v1)](https://github.com/0x3639/go-zenon-v1): Full Go 1.26 source code, Pebble v2 storage engine, 11 Bend 2.0.40 formal proof suites, and mixed-validator fuzzer.',
        '- [Repository README.md](https://raw.githubusercontent.com/0x3639/go-zenon-v1/main/README.md): Quickstart, verification matrix, CLI flags, and architecture summary.',
        '- [Goroutine & Lock Ownership Ledger (OWNERSHIP.tsv)](https://raw.githubusercontent.com/0x3639/go-zenon-v1/main/OWNERSHIP.tsv): Machine-readable goroutine owner, shutdown path, and lock rank registry.',
        '- [Bend 2.0.40 Formal Verification Spec (spec/09)](https://raw.githubusercontent.com/0x3639/go-zenon-v1/main/spec/09-BEND-FORMAL-VERIFICATION.md): 300 universal laws, 1,662 proofs/lemmas, 195 witnessed mutants, and 48 Go `-overlay` fault checks.',
        '',
      );

      await fs.writeFile(
        path.join(outDir, 'llms.txt'),
        llmsLines.join('\n'),
        'utf8',
      );

      // Build complete single-file /llms-full.txt
      const fullLines: string[] = [
        `# ${siteConfig.title} — Complete Documentation Corpus`,
        '',
        `> ${siteConfig.tagline}`,
        `> Canonical Site: ${siteBaseUrl}/`,
        `> LLM Index: ${siteBaseUrl}/llms.txt`,
        `> Repository: https://github.com/0x3639/go-zenon-v1`,
        '',
        '## Table of Contents',
        '',
      ];

      let pageNum = 0;
      for (const section of effectiveSections) {
        fullLines.push(`### ${section.heading}`);
        for (const id of section.items) {
          const doc = parsedById.get(id)!;
          pageNum += 1;
          fullLines.push(
            `${pageNum}. [${doc.title}](${doc.mdUrl}) — ${doc.description}`,
          );
        }
        fullLines.push('');
      }

      for (const section of effectiveSections) {
        for (const id of section.items) {
          const doc = parsedById.get(id)!;
          fullLines.push(
            '---',
            '',
            `<!-- Section: ${section.heading} | Source: ${doc.htmlUrl} | Markdown: ${doc.mdUrl} -->`,
            '',
            doc.body,
            '',
          );
        }
      }

      await fs.writeFile(
        path.join(outDir, 'llms-full.txt'),
        fullLines.join('\n'),
        'utf8',
      );
    },
  };
}
