import fs from 'node:fs/promises';
import path from 'node:path';
import type {LoadContext, Plugin} from '@docusaurus/types';

interface SectionSpec {
  heading: string;
  items: string[];
}

interface SpecChapterMeta {
  id: string;
  title: string;
  description: string;
}

interface ParsedDoc {
  id: string;
  routeBase: string;
  title: string;
  description: string;
  body: string;
  htmlUrl: string;
  mdUrl: string;
  relMdPath: string;
}

const DOC_SECTIONS: SectionSpec[] = [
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

const SPEC_CHAPTERS: SpecChapterMeta[] = [
  {
    id: '01-PERFORMANCE-FORENSICS',
    title: '01 — Performance Forensics: go-zenon vs zenon-rs & Path to 5×–10× Sync',
    description:
      'Forensic comparison of go-zenon vs zenon-rs storage, sync, allocation, and compaction bottlenecks, establishing the 5x-10x multi-core speedup roadmap.',
  },
  {
    id: '02-ARCHITECTURE-AND-SECURITY',
    title: '02 — Ground-Up Architecture, Multi-Threaded Sync, Hand-Rolled Crypto & Consensus Seam',
    description:
      'Clean-room L0-L9 acyclic package DAG, 4-stage parallel sync pipeline, lock/goroutine hierarchy, security invariants, and Narwhal & Tusk consensus upgrade seam.',
  },
  {
    id: '03-CRYPTO-TYPES-AND-ENCODINGS',
    title: '03 — Hand-Rolled Consensus Cryptography, Core Types, Wire Codecs & Storage Keys',
    description:
      'Bit-level specification for SHA3-256, Keccak-256, RIPEMD-160, Ed25519, secp256k1, BIP-340 Schnorr, Bech32/Bech32m, Protobuf, RLP, Zenon ABI, and VersionedStore key prefixes.',
  },
  {
    id: '04-CONSENSUS-POW-AND-CHAIN',
    title: '04 — Consensus Engine, GoRandV1 PRNG, PoW, Dynamic Plasma & Chain Management',
    description:
      'Exact GoRandV1 607-tap PRNG, Fisher-Yates Pillar election schedules, PoW difficulty & Dynamic Plasma formulas, delegation indexing, and ChainCache rollback.',
  },
  {
    id: '05-VERIFIER-AND-VM',
    title: '05 — Block Verifier, Deterministic VM Supervisor & Error Precedence',
    description:
      'Strict momentum and account-block verification ordering, embedded contract dispatch, undo-checkpoint rollback, and historical Alphanet enforcement height gates.',
  },
  {
    id: '06-EMBEDDED-CONTRACTS-CORE',
    title: '06 — Core Embedded Contracts (Plasma, Pillar, Token, Sentinel, Swap, Stake)',
    description:
      'Byte-level storage schemas, ABI methods, reward formulas, and historical quirks for Plasma, Pillar, Token, Sentinel, Swap, and Stake contracts.',
  },
  {
    id: '07-EMBEDDED-CONTRACTS-EXTENDED',
    title: '07 — Extended Embedded Contracts (Accelerator, Spork, HTLC, PTLC, Bridge, Liquidity)',
    description:
      'Complete contract state machines, guardian multisig/ECDSA rules, and spork-gated upgrades for Accelerator, Spork, HTLC, PTLC, Bridge, and Liquidity.',
  },
  {
    id: '08-NETWORK-SYNC-PILLAR-RPC-CLI',
    title: '08 — P2P Networking, Sync Protocol, Pillar Producer, JSON-RPC/WS, CLI & libznn',
    description:
      'Dual-stack DevP2P/RLPx + libp2p transport switching, sync & reorg protocol, Pillar producer loop, 15 JSON-RPC namespaces, CLI flags, config.json, and libznn C-ABI.',
  },
  {
    id: '09-BEND-FORMAL-VERIFICATION',
    title: '09 — Bend 2.0.40 + Lean 4.34.0 Formal Verification Architecture',
    description:
      'Six-step formal verification pipeline across 11 protocol suites: 300 universal laws, 1,662 proofs/lemmas, 195 witnessed mutants, Go differential traces, and 48 overlay faults.',
  },
  {
    id: '10-CLEAN-ROOM-REWRITE-PLAYBOOK',
    title: '10 — Clean-Room Rewrite Playbook, Phased Work Packages & Engineering Loops',
    description:
      'Clean-room Chinese Wall methodology, 8 build phases (Phase 0-7), 24 work packages (WP-0.1 to WP-7.3), exit gates, and verification discipline used to build go-zenon-v1.',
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
 * Rewrites internal doc/spec links (./foo, ../bar/baz, /docs/..., /spec/...)
 * into absolute .md URLs outside fenced code blocks so LLM clients navigating
 * raw Markdown stay in clean Markdown instead of fetching HTML pages.
 */
function rewriteInternalLinks(
  markdown: string,
  routeBase: string,
  docId: string,
  siteBaseUrl: string,
  knownDocs: Set<string>,
  knownSpecs: Set<string>,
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

        if (rawPath.startsWith('/docs/')) {
          const cid = rawPath.slice('/docs/'.length).replace(/\.mdx?$/, '');
          if (knownDocs.has(cid)) {
            return `${prefix}${siteBaseUrl}/docs/${cid}.md${anchor}${suffix}`;
          }
          return full;
        }
        if (rawPath.startsWith('/spec/')) {
          const cid = rawPath.slice('/spec/'.length).replace(/\.mdx?$/, '');
          if (knownSpecs.has(cid)) {
            return `${prefix}${siteBaseUrl}/spec/${cid}.md${anchor}${suffix}`;
          }
          return full;
        }
        if (rawPath.startsWith('./') || rawPath.startsWith('../')) {
          const joined = path.posix.normalize(
            docDir === '.' ? rawPath : path.posix.join(docDir, rawPath),
          );
          const cid = joined.replace(/\.mdx?$/, '');
          const lookup = routeBase === 'spec' ? knownSpecs : knownDocs;
          if (cid && lookup.has(cid)) {
            return `${prefix}${siteBaseUrl}/${routeBase}/${cid}.md${anchor}${suffix}`;
          }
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
      const specRoot = path.resolve(context.siteDir, '..', 'spec');
      const origin = siteConfig.url.replace(/\/+$/, '');
      const basePath = siteConfig.baseUrl.replace(/\/+$/, '');
      const siteBaseUrl = `${origin}${basePath}`;

      const discoveredDocIds = await listMarkdownFiles(docsRoot, docsRoot);
      const discoveredSpecIds = await listMarkdownFiles(specRoot, specRoot);
      const knownDocs = new Set(discoveredDocIds);
      const knownSpecs = new Set(discoveredSpecIds);

      const listedDocIds = new Set(DOC_SECTIONS.flatMap((s) => s.items));
      const unlistedDocIds = discoveredDocIds.filter((id) => !listedDocIds.has(id));
      const effectiveDocSections: SectionSpec[] =
        unlistedDocIds.length > 0
          ? [...DOC_SECTIONS, {heading: 'Additional Documentation', items: unlistedDocIds}]
          : DOC_SECTIONS;

      const specMetaById = new Map(SPEC_CHAPTERS.map((c) => [c.id, c]));
      const orderedSpecIds = [
        ...SPEC_CHAPTERS.map((c) => c.id).filter((id) => knownSpecs.has(id)),
        ...discoveredSpecIds.filter((id) => !specMetaById.has(id)),
      ];

      async function loadAndEmit(
        rootDir: string,
        routeBase: 'docs' | 'spec',
        id: string,
        fallbackTitle?: string,
        fallbackDesc?: string,
      ): Promise<ParsedDoc> {
        const mdPath = path.join(rootDir, `${id}.md`);
        const raw = await fs.readFile(mdPath, 'utf8');
        const {meta, body} = parseFrontmatter(raw);
        const h1Match = body.match(/^#\s+(.+)$/m);
        const title =
          meta.title ||
          fallbackTitle ||
          (h1Match ? h1Match[1].replace(/`/g, '').trim() : id);
        const description = meta.description || fallbackDesc || '';
        const cleanBody = rewriteInternalLinks(
          convertAdmonitions(body),
          routeBase,
          id,
          siteBaseUrl,
          knownDocs,
          knownSpecs,
        );
        const htmlUrl = `${siteBaseUrl}/${routeBase}/${id}`;
        const mdUrl = `${siteBaseUrl}/${routeBase}/${id}.md`;
        const relMdPath = path.join(routeBase, `${id}.md`);

        const outMdFile = path.join(outDir, relMdPath);
        await fs.mkdir(path.dirname(outMdFile), {recursive: true});
        const pageHeader = [
          '<!--',
          `Source: ${htmlUrl}`,
          `Markdown: ${mdUrl}`,
          `LLM Index: ${siteBaseUrl}/llms.txt`,
          `Full Corpus: ${siteBaseUrl}/llms-full.txt`,
          `Spec Corpus: ${siteBaseUrl}/llms-spec.txt`,
          '-->',
          '',
        ].join('\n');
        await fs.writeFile(outMdFile, `${pageHeader}${cleanBody}\n`, 'utf8');

        return {
          id,
          routeBase,
          title,
          description,
          body: cleanBody,
          htmlUrl,
          mdUrl,
          relMdPath,
        };
      }

      const parsedDocs = new Map<string, ParsedDoc>();
      for (const id of discoveredDocIds) {
        parsedDocs.set(id, await loadAndEmit(docsRoot, 'docs', id));
      }

      const parsedSpecs = new Map<string, ParsedDoc>();
      for (const id of orderedSpecIds) {
        const meta = specMetaById.get(id);
        parsedSpecs.set(
          id,
          await loadAndEmit(specRoot, 'spec', id, meta?.title, meta?.description),
        );
      }

      const totalPages = discoveredDocIds.length + orderedSpecIds.length;

      // 1. Build spec-compliant /llms.txt (https://llmstxt.org/)
      const llmsLines: string[] = [
        `# ${siteConfig.title}`,
        '',
        `> ${siteConfig.tagline} This documentation site exposes clean per-page Markdown mirrors (\`<page-url>.md\`), a standalone Clean-Room Validator Specification corpus (\`llms-spec.txt\`), and a complete single-file corpus (\`llms-full.txt\`) for AI coding agents, RAG pipelines, and direct LLM ingestion.`,
        '',
        '## Full Documentation Corpora',
        '',
        `- [Complete Documentation + Spec (Single-File Markdown)](${siteBaseUrl}/llms-full.txt): All ${totalPages} pages (${discoveredDocIds.length} guides/references + ${orderedSpecIds.length} clean-room validator spec chapters) concatenated in clean Markdown.`,
        `- [Clean-Room Validator Specification Only (spec/01–10)](${siteBaseUrl}/llms-spec.txt): Standalone single-file Markdown corpus of the complete 10-chapter specification used to rewrite go-zenon-v1 from scratch.`,
        `- [Documentation Home (HTML)](${siteBaseUrl}/): Interactive site styled after Syrius.`,
        '',
      ];

      for (const section of effectiveDocSections) {
        llmsLines.push(`## ${section.heading}`, '');
        for (const id of section.items) {
          const doc = parsedDocs.get(id);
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

      llmsLines.push('## Clean-Room Validator Rewrite Specification (spec/01–10)', '');
      for (const id of orderedSpecIds) {
        const spec = parsedSpecs.get(id)!;
        const descSuffix = spec.description ? `: ${spec.description}` : '';
        llmsLines.push(`- [${spec.title}](${spec.mdUrl})${descSuffix}`);
      }
      llmsLines.push('');

      llmsLines.push(
        '## Optional',
        '',
        '- [GitHub Repository (0x3639/go-zenon-v1)](https://github.com/0x3639/go-zenon-v1): Full Go 1.26 source code, Pebble v2 storage engine, 11 Bend 2.0.40 formal proof suites, and mixed-validator fuzzer.',
        '- [Repository README.md](https://raw.githubusercontent.com/0x3639/go-zenon-v1/main/README.md): Quickstart, verification matrix, CLI flags, and architecture summary.',
        '- [Goroutine & Lock Ownership Ledger (OWNERSHIP.tsv)](https://raw.githubusercontent.com/0x3639/go-zenon-v1/main/OWNERSHIP.tsv): Machine-readable goroutine owner, shutdown path, and lock rank registry.',
        '',
      );

      await fs.writeFile(
        path.join(outDir, 'llms.txt'),
        llmsLines.join('\n'),
        'utf8',
      );

      // 2. Build standalone /llms-spec.txt (all 10 clean-room rewrite spec chapters)
      const specLines: string[] = [
        `# ${siteConfig.title} — Clean-Room Validator Rewrite Specification (spec/01–10)`,
        '',
        `> Complete 10-chapter specification used to implement go-zenon-v1 from scratch with 100% Alphanet consensus parity.`,
        `> Canonical Site: ${siteBaseUrl}/spec/01-PERFORMANCE-FORENSICS`,
        `> LLM Index: ${siteBaseUrl}/llms.txt`,
        `> Full Corpus (Docs + Spec): ${siteBaseUrl}/llms-full.txt`,
        `> Repository: https://github.com/0x3639/go-zenon-v1/tree/main/spec`,
        '',
        '## Chapters',
        '',
      ];

      orderedSpecIds.forEach((id, idx) => {
        const spec = parsedSpecs.get(id)!;
        specLines.push(
          `${idx + 1}. [${spec.title}](${spec.mdUrl}) — ${spec.description}`,
        );
      });
      specLines.push('');

      for (const id of orderedSpecIds) {
        const spec = parsedSpecs.get(id)!;
        specLines.push(
          '---',
          '',
          `<!-- Spec Chapter: ${spec.id} | Source: ${spec.htmlUrl} | Markdown: ${spec.mdUrl} -->`,
          '',
          spec.body,
          '',
        );
      }

      await fs.writeFile(
        path.join(outDir, 'llms-spec.txt'),
        specLines.join('\n'),
        'utf8',
      );

      // 3. Build complete single-file /llms-full.txt (all 14 docs + all 10 spec chapters)
      const fullLines: string[] = [
        `# ${siteConfig.title} — Complete Documentation & Specification Corpus`,
        '',
        `> ${siteConfig.tagline}`,
        `> Canonical Site: ${siteBaseUrl}/`,
        `> LLM Index: ${siteBaseUrl}/llms.txt`,
        `> Spec-Only Corpus: ${siteBaseUrl}/llms-spec.txt`,
        `> Repository: https://github.com/0x3639/go-zenon-v1`,
        '',
        '## Table of Contents',
        '',
      ];

      let pageNum = 0;
      for (const section of effectiveDocSections) {
        fullLines.push(`### ${section.heading}`);
        for (const id of section.items) {
          const doc = parsedDocs.get(id)!;
          pageNum += 1;
          fullLines.push(
            `${pageNum}. [${doc.title}](${doc.mdUrl}) — ${doc.description}`,
          );
        }
        fullLines.push('');
      }

      fullLines.push('### Clean-Room Validator Rewrite Specification (spec/01–10)');
      for (const id of orderedSpecIds) {
        const spec = parsedSpecs.get(id)!;
        pageNum += 1;
        fullLines.push(
          `${pageNum}. [${spec.title}](${spec.mdUrl}) — ${spec.description}`,
        );
      }
      fullLines.push('');

      for (const section of effectiveDocSections) {
        for (const id of section.items) {
          const doc = parsedDocs.get(id)!;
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

      for (const id of orderedSpecIds) {
        const spec = parsedSpecs.get(id)!;
        fullLines.push(
          '---',
          '',
          `<!-- Section: Clean-Room Rewrite Spec | Source: ${spec.htmlUrl} | Markdown: ${spec.mdUrl} -->`,
          '',
          spec.body,
          '',
        );
      }

      await fs.writeFile(
        path.join(outDir, 'llms-full.txt'),
        fullLines.join('\n'),
        'utf8',
      );
    },
  };
}
