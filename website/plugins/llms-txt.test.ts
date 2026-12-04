/**
 * Tests for the llms.txt / llms-full.txt / llms-spec.txt / `.md` mirror
 * generator (LUP-228, #85): draft, unlisted and `_`-prefixed partial pages
 * must follow Docusaurus' publishing rules, and `.mdx` sources must load.
 *
 * Run: npm test  (Node >= 22.18 for built-in TypeScript type stripping)
 */
import assert from 'node:assert/strict';
import fs from 'node:fs/promises';
import os from 'node:os';
import path from 'node:path';
import {after, before, describe, test} from 'node:test';
import type {LoadContext, ParseFrontMatter, Plugin} from '@docusaurus/types';
import llmsTxtPlugin, {
  DOC_SECTIONS,
  SPEC_CHAPTERS,
  listMarkdownFiles,
  readSourcePage,
  resolveVisibility,
} from './llms-txt.ts';

type PostBuildProps = Parameters<NonNullable<Plugin<void>['postBuild']>>[0];

const SITE_CONFIG = {
  title: 'Fixture Site',
  tagline: 'Fixture tagline.',
  url: 'https://example.test',
  baseUrl: '/site/',
};
const BASE = 'https://example.test/site';

async function writeFile(file: string, content: string): Promise<void> {
  await fs.mkdir(path.dirname(file), {recursive: true});
  await fs.writeFile(file, content, 'utf8');
}

function page(frontMatter: string[] | null, body: string): string {
  const fm = frontMatter ? `---\n${frontMatter.join('\n')}\n---\n\n` : '';
  return `${fm}${body}\n`;
}

async function listFiles(dir: string): Promise<string[]> {
  const out: string[] = [];
  async function walk(current: string): Promise<void> {
    for (const entry of await fs.readdir(current, {withFileTypes: true})) {
      const full = path.join(current, entry.name);
      if (entry.isDirectory()) {
        await walk(full);
      } else {
        out.push(path.relative(dir, full).split(path.sep).join('/'));
      }
    }
  }
  await walk(dir);
  return out.sort();
}

async function runPlugin(
  siteDir: string,
  outDir: string,
  siteConfigExtra: Record<string, unknown> = {},
): Promise<void> {
  const plugin = llmsTxtPlugin({siteDir} as unknown as LoadContext);
  await plugin.postBuild!({
    outDir,
    siteConfig: {...SITE_CONFIG, ...siteConfigExtra},
  } as unknown as PostBuildProps);
}

async function readOut(outDir: string, rel: string): Promise<string> {
  return fs.readFile(path.join(outDir, rel), 'utf8');
}

// ---------------------------------------------------------------------------
// Fixture: every curated DOC_SECTIONS / SPEC_CHAPTERS page plus edge cases.
// Every page that must never be published carries a SECRET_* marker; every
// unlisted page carries an UNLISTED_* marker.
// ---------------------------------------------------------------------------

const CURATED_DRAFT = 'verification/mixed-testnet-fuzzing';
// The only item of the "Developers" section: the whole section must vanish.
const CURATED_DRAFT_SOLE = 'developers/go-zenon-v1-vs-zenon-rs-architecture';
const CURATED_UNLISTED = 'reference/cli-and-config';
const SPEC_DRAFT = '05-VERIFIER-AND-VM';
const SPEC_UNLISTED = '06-EMBEDDED-CONTRACTS-CORE';

/** Public extra docs (not in DOC_SECTIONS) and their front matter/body. */
const PUBLIC_EXTRAS: Record<string, string> = {
  'extras/plain.md': page(null, '# Plain Page\n\nPUBLIC_PLAIN'),
  'extras/component.mdx': page(
    ['title: MDX Component Page', 'description: An MDX page'],
    "import Tabs from '@theme/Tabs';\n\n<Tabs>PUBLIC_MDX</Tabs>",
  ),
  'extras/draft-false.md': page(['draft: false'], 'PUBLIC_DRAFT_FALSE'),
  'extras/draft-false-quoted.md': page(['draft: "false"'], 'PUBLIC_DRAFT_FALSE_QUOTED'),
  'extras/draft-false-upper.md': page(["draft: 'FALSE'"], 'PUBLIC_DRAFT_FALSE_UPPER'),
  'extras/draft-note.md': page(
    ['draft_note: true', 'not_draft: true', 'Draft: true'],
    'PUBLIC_DRAFT_NOTE',
  ),
  'extras/draft-commented.md': page(
    ['# draft: true', 'title: Commented Draft Flag'],
    'PUBLIC_DRAFT_COMMENTED',
  ),
  'extras/draft-nested.md': page(['meta:', '  draft: true'], 'PUBLIC_DRAFT_NESTED'),
  'extras/draft-in-body.md': page(null, 'draft: true\n\nPUBLIC_DRAFT_IN_BODY'),
};

/** Draft docs: front matter variants Docusaurus treats as `draft: true`. */
const DRAFT_EXTRAS: Record<string, string> = {
  'extras/draft.md': page(['draft: true'], 'SECRET_DRAFT_PLAIN'),
  'extras/draft-upper.md': page(['draft: TRUE'], 'SECRET_DRAFT_UPPER'),
  'extras/draft-quoted.md': page(['draft: "True"'], 'SECRET_DRAFT_QUOTED'),
  'extras/draft-single-quoted.md': page(["draft: 'true'"], 'SECRET_DRAFT_SQUOTED'),
  'extras/draft-comment.md': page(['draft: true   # still WIP'], 'SECRET_DRAFT_COMMENT'),
  'extras/draft-spacing.md': page(['draft :   true  '], 'SECRET_DRAFT_SPACING'),
  'extras/draft-quoted-key.md': page(['"draft": true'], 'SECRET_DRAFT_QKEY'),
  'extras/draft-crlf.md': '---\r\ntitle: CRLF\r\ndraft: true\r\n---\r\n\r\nSECRET_DRAFT_CRLF\r\n',
  'extras/draft-bom.md': '﻿---\ndraft: true\n---\n\nSECRET_DRAFT_BOM\n',
  // Closing delimiter at EOF without a trailing newline (and no body).
  'extras/draft-eof.md': '---\ntitle: SECRET_DRAFT_EOF_TITLE\ndraft: true\n---',
  'extras/draft-next-line.md': '---\ndraft:\n  true\n---\n\nSECRET_DRAFT_NEXT_LINE\n',
  'extras/draft-open-space.md': '--- \ndraft: true\n---\n\nSECRET_DRAFT_OPEN_SPACE\n',
  'extras/draft-mdx.mdx': page(['draft: true'], '<b>SECRET_DRAFT_MDX</b>'),
};

const UNLISTED_EXTRAS: Record<string, string> = {
  'extras/unlisted.md': page(['unlisted: true'], '# Unlisted\n\nUNLISTED_PLAIN'),
  'extras/unlisted-mdx.mdx': page(['unlisted: "TRUE"'], '<b>UNLISTED_MDX</b>'),
};

/** Files Docusaurus never loads as docs. */
const NEVER_LOADED: Record<string, string> = {
  '_partial.md': 'SECRET_PARTIAL_ROOT',
  '_partials/secret.md': 'SECRET_PARTIAL_DIR',
  'extras/_snippet.mdx': 'SECRET_PARTIAL_NESTED',
  'extras/_nested/deep.md': 'SECRET_PARTIAL_NESTED_DIR',
  '__tests__/fixture.md': 'SECRET_TESTS_DIR',
  '.hidden/secret.md': 'SECRET_DOT_DIR',
  'extras/.dotfile.md': 'SECRET_DOT_FILE',
  'extras/UPPER.MD': 'SECRET_UPPER_EXT',
  'extras/notes.txt': 'SECRET_TXT',
};

const INTRO_BODY = [
  '# Intro',
  '',
  'PUBLIC_INTRO',
  '',
  '- [unlisted](./extras/unlisted.md)',
  '- [draft](./extras/draft.md)',
  '- [mdx](./extras/component.mdx)',
  '- [abs](/docs/extras/plain)',
  '- [partial](./_partial.md)',
].join('\n');

async function buildFixture(root: string): Promise<{siteDir: string; outDir: string}> {
  const siteDir = path.join(root, 'site');
  const docsDir = path.join(siteDir, 'docs');
  const specDir = path.join(root, 'spec');
  const outDir = path.join(root, 'out');

  for (const id of DOC_SECTIONS.flatMap((s) => s.items)) {
    let fm = [`title: Curated ${id}`, `description: Curated doc ${id}`];
    let marker = `CURATED[${id}]`;
    if (id === CURATED_DRAFT || id === CURATED_DRAFT_SOLE) {
      fm = [...fm, 'draft: true'];
      marker = `SECRET_CURATED_DRAFT[${id}]`;
    } else if (id === CURATED_UNLISTED) {
      fm = [...fm, 'unlisted: true'];
      marker = `UNLISTED_CURATED[${id}]`;
    }
    const body = id === 'intro' ? `${INTRO_BODY}\n\n${marker}` : `# ${id}\n\n${marker}`;
    await writeFile(path.join(docsDir, `${id}.md`), page(fm, body));
  }
  const extras = {...PUBLIC_EXTRAS, ...DRAFT_EXTRAS, ...UNLISTED_EXTRAS};
  for (const [rel, content] of Object.entries(extras)) {
    await writeFile(path.join(docsDir, rel), content);
  }
  for (const [rel, marker] of Object.entries(NEVER_LOADED)) {
    await writeFile(path.join(docsDir, rel), page(null, `# Secret\n\n${marker}`));
  }

  for (const {id} of SPEC_CHAPTERS) {
    let fm: string[] | null = null;
    let marker = `SPEC[${id}]`;
    if (id === SPEC_DRAFT) {
      fm = ['draft: true'];
      marker = 'SECRET_SPEC_DRAFT';
    } else if (id === SPEC_UNLISTED) {
      fm = ['unlisted: true'];
      marker = 'UNLISTED_SPEC';
    }
    await writeFile(path.join(specDir, `${id}.md`), page(fm, `# ${id}\n\n${marker}`));
  }
  await writeFile(
    path.join(specDir, '11-APPENDIX.mdx'),
    page(['title: 11 — Appendix', 'description: Extra chapter'], 'PUBLIC_SPEC_MDX'),
  );
  await writeFile(path.join(specDir, '_shared.md'), 'SECRET_SPEC_PARTIAL\n');
  await writeFile(
    path.join(specDir, 'drafts/12-WIP.md'),
    page(['draft: true'], 'SECRET_SPEC_DRAFT_NESTED'),
  );

  return {siteDir, outDir};
}

const stripExt = (rel: string) => rel.replace(/\.mdx?$/, '');

/** Matches `url` or `url.md` as a whole URL (not a prefix of a longer path). */
function urlPattern(url: string): RegExp {
  const escaped = url.replace(/[.*+?^${}()|[\]\\]/g, '\\$&');
  return new RegExp(`${escaped}(?:\\.md)?(?![\\w./-])`);
}

describe('llmsTxtPlugin postBuild on a fixture tree', () => {
  let tmp: string;
  let outDir: string;
  let outFiles: string[];
  let llms: string;
  let full: string;
  let spec: string;

  before(async () => {
    tmp = await fs.mkdtemp(path.join(os.tmpdir(), 'llms-txt-'));
    const fixture = await buildFixture(tmp);
    outDir = fixture.outDir;
    await runPlugin(fixture.siteDir, outDir);
    outFiles = await listFiles(outDir);
    llms = await readOut(outDir, 'llms.txt');
    full = await readOut(outDir, 'llms-full.txt');
    spec = await readOut(outDir, 'llms-spec.txt');
  });

  after(async () => {
    await fs.rm(tmp, {recursive: true, force: true});
  });

  test('emits exactly the expected artifacts and .md mirrors', () => {
    const curatedMirrored = DOC_SECTIONS.flatMap((s) => s.items).filter(
      (id) => id !== CURATED_DRAFT && id !== CURATED_DRAFT_SOLE,
    );
    const expected = [
      'llms.txt',
      'llms-full.txt',
      'llms-spec.txt',
      ...curatedMirrored.map((id) => `docs/${id}.md`),
      ...Object.keys(PUBLIC_EXTRAS).map((rel) => `docs/${stripExt(rel)}.md`),
      ...Object.keys(UNLISTED_EXTRAS).map((rel) => `docs/${stripExt(rel)}.md`),
      ...SPEC_CHAPTERS.filter((c) => c.id !== SPEC_DRAFT).map((c) => `spec/${c.id}.md`),
      'spec/11-APPENDIX.md',
    ].sort();
    assert.deepEqual(outFiles, expected);
  });

  test('draft, partial, hidden and non-Markdown content never reaches any artifact', async () => {
    for (const rel of outFiles) {
      const content = await readOut(outDir, rel);
      const leaked = content.match(/SECRET_[A-Z_]+/g);
      assert.equal(leaked, null, `${rel} leaks ${leaked?.join(', ')}`);
      // No artifact links to a draft page's URL (HTML or .md form).
      for (const draftUrl of [
        `${BASE}/docs/${CURATED_DRAFT}`,
        `${BASE}/docs/${CURATED_DRAFT_SOLE}`,
        ...Object.keys(DRAFT_EXTRAS).map((rel) => `${BASE}/docs/${stripExt(rel)}`),
        `${BASE}/spec/${SPEC_DRAFT}`,
      ]) {
        assert.doesNotMatch(content, urlPattern(draftUrl), `${rel} links ${draftUrl}`);
      }
      assert.ok(!content.includes(`${BASE}/spec/drafts/`), `${rel} links nested draft spec`);
      assert.ok(!content.includes(`${BASE}/docs/_`), `${rel} links a partial`);
      assert.ok(!content.includes(`${BASE}/spec/_`), `${rel} links a spec partial`);
    }
  });

  test('unlisted pages get a standalone mirror but stay out of every index and corpus', async () => {
    const unlistedDocIds = [CURATED_UNLISTED, ...Object.keys(UNLISTED_EXTRAS).map(stripExt)];
    for (const id of unlistedDocIds) {
      const mirror = await readOut(outDir, `docs/${id}.md`);
      assert.match(mirror, /UNLISTED_/);
      assert.ok(mirror.includes(`Source: ${BASE}/docs/${id}\n`));
      assert.ok(!llms.includes(`${BASE}/docs/${id}.md`), `llms.txt lists ${id}`);
      assert.ok(!full.includes(`Markdown: ${BASE}/docs/${id}.md -->`), `llms-full.txt embeds ${id}`);
      const tocLine = new RegExp(`^\\d+\\. \\[.*\\]\\(${BASE}/docs/${id}\\.md\\)`, 'm');
      assert.doesNotMatch(full, tocLine, `llms-full.txt TOC lists ${id}`);
    }
    const specMirror = await readOut(outDir, `spec/${SPEC_UNLISTED}.md`);
    assert.match(specMirror, /UNLISTED_SPEC/);
    for (const corpus of [llms, full, spec]) {
      assert.ok(!corpus.includes(`${BASE}/spec/${SPEC_UNLISTED}.md`));
      assert.doesNotMatch(corpus, /UNLISTED_[A-Z_]+/);
    }
  });

  test('llms.txt lists exactly the public pages, dropping emptied sections', () => {
    const listed = [...llms.matchAll(/^- \[[^\]]*\]\((https:\/\/example\.test\/site\/[^)]+)\)/gm)]
      .map((m) => m[1])
      .filter((url) => url.endsWith('.md'));
    const publicCurated = DOC_SECTIONS.flatMap((s) => s.items).filter(
      (id) => ![CURATED_DRAFT, CURATED_DRAFT_SOLE, CURATED_UNLISTED].includes(id),
    );
    const publicExtras = Object.keys(PUBLIC_EXTRAS).map(stripExt).sort();
    const publicSpecs = [
      ...SPEC_CHAPTERS.map((c) => c.id).filter((id) => id !== SPEC_DRAFT && id !== SPEC_UNLISTED),
      '11-APPENDIX',
    ];
    assert.deepEqual(listed, [
      ...publicCurated.map((id) => `${BASE}/docs/${id}.md`),
      ...publicExtras.map((id) => `${BASE}/docs/${id}.md`),
      ...publicSpecs.map((id) => `${BASE}/spec/${id}.md`),
    ]);

    assert.doesNotMatch(llms, /^## Developers$/m);
    assert.match(llms, /^## Additional Documentation$/m);
    assert.match(llms, /\[MDX Component Page\]\(https:\/\/example\.test\/site\/docs\/extras\/component\.md\): An MDX page/);
    assert.match(llms, /\[11 — Appendix\]\(https:\/\/example\.test\/site\/spec\/11-APPENDIX\.md\): Extra chapter/);
    const docs = publicCurated.length + publicExtras.length;
    assert.ok(
      llms.includes(
        `All ${docs + publicSpecs.length} pages (${docs} guides/references + ${publicSpecs.length} clean-room validator spec chapters)`,
      ),
    );
  });

  test('llms-full.txt and llms-spec.txt aggregate only public pages, in order', () => {
    for (const marker of ['PUBLIC_INTRO', 'PUBLIC_PLAIN', 'PUBLIC_MDX', 'PUBLIC_DRAFT_FALSE_QUOTED', 'PUBLIC_DRAFT_NOTE', 'PUBLIC_DRAFT_IN_BODY', 'PUBLIC_SPEC_MDX']) {
      assert.ok(full.includes(marker), `llms-full.txt is missing ${marker}`);
    }
    const specChapters = [...spec.matchAll(/^<!-- Spec Chapter: (\S+) /gm)].map((m) => m[1]);
    assert.deepEqual(specChapters, [
      ...SPEC_CHAPTERS.map((c) => c.id).filter((id) => id !== SPEC_DRAFT && id !== SPEC_UNLISTED),
      '11-APPENDIX',
    ]);
    assert.ok(spec.includes('PUBLIC_SPEC_MDX'));
    const fullSpecSections = [...full.matchAll(/^<!-- Section: Clean-Room Rewrite Spec \| Source: \S+\/spec\/(\S+) \|/gm)].map((m) => m[1]);
    assert.deepEqual(fullSpecSections, specChapters);
  });

  test('.mdx sources are read with their real extension and mirrored as .md', async () => {
    const mirror = await readOut(outDir, 'docs/extras/component.md');
    assert.ok(mirror.includes(`Source: ${BASE}/docs/extras/component\n`));
    assert.ok(mirror.includes('<Tabs>PUBLIC_MDX</Tabs>'));
    assert.ok(!mirror.includes('title: MDX Component Page'), 'front matter leaked into body');
    const specMirror = await readOut(outDir, 'spec/11-APPENDIX.md');
    assert.ok(specMirror.includes('PUBLIC_SPEC_MDX'));
  });

  test('internal links rewrite to mirrors for public/unlisted pages only', async () => {
    const intro = await readOut(outDir, 'docs/intro.md');
    assert.ok(intro.includes(`[unlisted](${BASE}/docs/extras/unlisted.md)`));
    assert.ok(intro.includes(`[mdx](${BASE}/docs/extras/component.md)`));
    assert.ok(intro.includes(`[abs](${BASE}/docs/extras/plain.md)`));
    // Draft and partial targets have no mirror: links are left as authored.
    assert.ok(intro.includes('[draft](./extras/draft.md)'));
    assert.ok(intro.includes('[partial](./_partial.md)'));
  });
});

describe('listMarkdownFiles', () => {
  test('applies Docusaurus include/exclude rules and keeps real extensions', async (t) => {
    const tmp = await fs.mkdtemp(path.join(os.tmpdir(), 'llms-list-'));
    t.after(() => fs.rm(tmp, {recursive: true, force: true}));
    const files: Record<string, string> = {
      'a.md': '',
      'b.mdx': '',
      'nested/c.md': '',
      'nested/deeper/d.mdx': '',
      '_partial.md': '',
      '_partials/secret.md': '',
      'nested/_inner.mdx': '',
      'nested/_dir/e.md': '',
      '.hidden/f.md': '',
      '.g.md': '',
      'H.MD': '',
      'i.Mdx': '',
      'j.txt': '',
      'k.md.bak': '',
    };
    for (const [rel, content] of Object.entries(files)) {
      await writeFile(path.join(tmp, rel), content);
    }
    const listed = await listMarkdownFiles(tmp);
    assert.deepEqual(
      listed.map((f) => [f.id, path.relative(tmp, f.filePath).split(path.sep).join('/')]),
      [
        ['a', 'a.md'],
        ['b', 'b.mdx'],
        ['nested/c', 'nested/c.md'],
        ['nested/deeper/d', 'nested/deeper/d.mdx'],
      ],
    );
  });

  // Docusaurus' ensureNoDuplicateDocId also throws, before drafts are removed.
  test('rejects an id provided by both .md and .mdx', async (t) => {
    const tmp = await fs.mkdtemp(path.join(os.tmpdir(), 'llms-dup-'));
    t.after(() => fs.rm(tmp, {recursive: true, force: true}));
    await writeFile(path.join(tmp, 'dup.md'), '');
    await writeFile(path.join(tmp, 'dup.mdx'), '');
    await assert.rejects(listMarkdownFiles(tmp), /Ambiguous page id 'dup'/);
  });
});

describe('front matter visibility parsing (Docusaurus parity)', () => {
  const cases: Array<[string, string, 'public' | 'unlisted' | 'draft']> = [
    ['no front matter', '# Title\n\nbody\n', 'public'],
    ['empty front matter', '---\n---\nbody\n', 'public'],
    ['draft: true', '---\ndraft: true\n---\nbody\n', 'draft'],
    ['draft: True', '---\ndraft: True\n---\nbody\n', 'draft'],
    ['draft: TRUE', '---\ndraft: TRUE\n---\nbody\n', 'draft'],
    ['draft: "true"', '---\ndraft: "true"\n---\nbody\n', 'draft'],
    ["draft: 'tRuE'", "---\ndraft: 'tRuE'\n---\nbody\n", 'draft'],
    ['inline comment', '---\ndraft: true # wip\n---\nbody\n', 'draft'],
    ['extra whitespace', '---\n  \ndraft  :    true   \n---\nbody\n', 'draft'],
    ['CRLF', '---\r\ndraft: true\r\n---\r\nbody\r\n', 'draft'],
    ['BOM', '﻿---\ndraft: true\n---\nbody\n', 'draft'],
    ['closing --- at EOF', '---\ndraft: true\n---', 'draft'],
    ['value on next line', '---\ndraft:\n  true\n---\nbody\n', 'draft'],
    ['trailing space after opening ---', '--- \ndraft: true\n---\nbody\n', 'draft'],
    ['draft: false', '---\ndraft: false\n---\nbody\n', 'public'],
    ['draft: "false"', '---\ndraft: "false"\n---\nbody\n', 'public'],
    ['draft: False', '---\ndraft: False\n---\nbody\n', 'public'],
    ['draft_note: true', '---\ndraft_note: true\n---\nbody\n', 'public'],
    ['mydraft: true', '---\nmydraft: true\n---\nbody\n', 'public'],
    ['Draft: true (keys are case-sensitive)', '---\nDraft: true\n---\nbody\n', 'public'],
    ['commented-out draft', '---\n# draft: true\ntitle: x\n---\nbody\n', 'public'],
    ['comment says true, value false', '---\ndraft: false # was true\n---\nbody\n', 'public'],
    ['nested draft key', '---\nmeta:\n  draft: true\n---\nbody\n', 'public'],
    ['draft text in body only', 'draft: true\n\nbody\n', 'public'],
    ['not front matter (leading blank line)', '\n---\ndraft: true\n---\nbody\n', 'public'],
    ['not front matter (---- opener)', '----\ndraft: true\n----\nbody\n', 'public'],
    ['unlisted: true', '---\nunlisted: true\n---\nbody\n', 'unlisted'],
    ['unlisted: "TRUE"', '---\nunlisted: "TRUE"\n---\nbody\n', 'unlisted'],
    ['unlisted: false', '---\nunlisted: false\n---\nbody\n', 'public'],
    ['unlisted_note: true', '---\nunlisted_note: true\n---\nbody\n', 'public'],
  ];

  let tmp: string;
  before(async () => {
    tmp = await fs.mkdtemp(path.join(os.tmpdir(), 'llms-fm-'));
  });
  after(async () => {
    await fs.rm(tmp, {recursive: true, force: true});
  });

  cases.forEach(([name, content, expected], i) => {
    test(`${name} -> ${expected}`, async () => {
      const filePath = path.join(tmp, `case-${i}.md`);
      await writeFile(filePath, content);
      const parsed = await readSourcePage({id: `case-${i}`, filePath});
      assert.equal(parsed.visibility, expected);
      assert.ok(!parsed.body.includes('\r'), 'body keeps CR characters');
    });
  });

  test('body excludes front matter and is LF-normalized', async () => {
    const filePath = path.join(tmp, 'body.md');
    await writeFile(filePath, '---\r\ntitle: T\r\n---\r\n\r\n# H\r\n\r\nline\r\n');
    const parsed = await readSourcePage({id: 'body', filePath});
    assert.equal(parsed.body, '# H\n\nline');
    assert.equal(parsed.frontMatter.title, 'T');
  });

  const invalid: Array<[string, string]> = [
    ['draft: yes', '---\ndraft: yes\n---\n'],
    ['draft: 1', '---\ndraft: 1\n---\n'],
    ['draft: (empty)', '---\ndraft:\n---\n'],
    ['draft: " true"', '---\ndraft: " true"\n---\n'],
    ['unlisted: on', '---\nunlisted: on\n---\n'],
    ['draft and unlisted', '---\ndraft: true\nunlisted: true\n---\n'],
  ];
  for (const [name, content] of invalid) {
    test(`rejects ${name} like Docusaurus does`, async () => {
      const filePath = path.join(tmp, `invalid-${name.replace(/\W+/g, '_')}.md`);
      await writeFile(filePath, content);
      await assert.rejects(readSourcePage({id: 'x', filePath}), /\[llms-txt\]/);
    });
  }

  test('resolveVisibility accepts already-parsed booleans', () => {
    assert.equal(resolveVisibility({}, 'f'), 'public');
    assert.equal(resolveVisibility({draft: false, unlisted: false}, 'f'), 'public');
    assert.equal(resolveVisibility({draft: true}, 'f'), 'draft');
    assert.equal(resolveVisibility({unlisted: true}, 'f'), 'unlisted');
  });
});

describe('llmsTxtPlugin wiring', () => {
  let tmp: string;
  let siteDir: string;
  before(async () => {
    tmp = await fs.mkdtemp(path.join(os.tmpdir(), 'llms-wiring-'));
    ({siteDir} = await buildFixture(tmp));
  });
  after(async () => {
    await fs.rm(tmp, {recursive: true, force: true});
  });

  test("uses the site's markdown.parseFrontMatter (with the default parser available)", async () => {
    const outDir = path.join(tmp, 'out-custom');
    const seen: string[] = [];
    const parseFrontMatter: ParseFrontMatter = async (params) => {
      seen.push(params.filePath);
      const result = await params.defaultParseFrontMatter(params);
      if (params.filePath.endsWith(path.join('extras', 'plain.md'))) {
        return {...result, frontMatter: {...result.frontMatter, draft: true}};
      }
      return result;
    };
    await runPlugin(siteDir, outDir, {markdown: {parseFrontMatter}});
    assert.ok(seen.some((f) => f.endsWith('component.mdx')));
    await assert.rejects(fs.access(path.join(outDir, 'docs/extras/plain.md')));
    const llms = await readOut(outDir, 'llms.txt');
    assert.ok(!llms.includes('extras/plain'));
  });

  test('still rejects a DOC_SECTIONS entry with no source file', async () => {
    await fs.rm(path.join(siteDir, 'docs/intro.md'));
    try {
      await assert.rejects(
        runPlugin(siteDir, path.join(tmp, 'out-missing')),
        /Sidebar doc 'intro' not found/,
      );
    } finally {
      await writeFile(path.join(siteDir, 'docs/intro.md'), page(null, INTRO_BODY));
    }
  });

  test('fails the build on an uninterpretable draft flag instead of publishing', async () => {
    const bad = path.join(siteDir, 'docs/extras/bad-flag.md');
    await writeFile(bad, page(['draft: yes'], 'SECRET_BAD_FLAG'));
    try {
      await assert.rejects(
        runPlugin(siteDir, path.join(tmp, 'out-bad')),
        /"draft" must be a boolean/,
      );
    } finally {
      await fs.rm(bad);
    }
  });
});

describe('llmsTxtPlugin on the real website/docs + spec tree', () => {
  test('mirrors and lists every curated doc and spec chapter', async (t) => {
    const siteDir = path.resolve(import.meta.dirname, '..');
    const outDir = await fs.mkdtemp(path.join(os.tmpdir(), 'llms-real-'));
    t.after(() => fs.rm(outDir, {recursive: true, force: true}));
    await runPlugin(siteDir, outDir);
    const llms = await readOut(outDir, 'llms.txt');
    const spec = await readOut(outDir, 'llms-spec.txt');
    for (const id of DOC_SECTIONS.flatMap((s) => s.items)) {
      await fs.access(path.join(outDir, `docs/${id}.md`));
      assert.ok(llms.includes(`${BASE}/docs/${id}.md`), `llms.txt misses ${id}`);
    }
    for (const {id, title} of SPEC_CHAPTERS) {
      await fs.access(path.join(outDir, `spec/${id}.md`));
      assert.ok(llms.includes(`[${title}](${BASE}/spec/${id}.md)`), `llms.txt misses ${id}`);
      assert.ok(spec.includes(`<!-- Spec Chapter: ${id} |`), `llms-spec.txt misses ${id}`);
    }
  });
});
