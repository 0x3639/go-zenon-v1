/**
 * Turns the built site into redirects to the docs' new address. The project
 * moved to zenon-network/go-zenon, and every page kept its path there.
 *
 * GitHub Pages cannot send HTTP redirects, so each HTML page becomes a stub
 * that forwards the browser and names the new page as canonical. Text files
 * cannot forward anyone, so they are replaced by a line with the new address.
 */
import fs from 'node:fs/promises';
import path from 'node:path';

const OLD_PATH = '/go-zenon-v1/';
const OLD_SITE = `https://zenon-network.github.io${OLD_PATH}`;
const NEW_SITE = 'https://zenon-network.github.io/go-zenon/';
const BUILD_DIR = path.join(import.meta.dirname, '..', 'build');

function page(title: string, head: string, target: string): string {
  return `<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>${title}</title>
${head}
</head>
<body>
<p>The go-zenon-v1 docs have moved to <a href="${target}">${target}</a>.</p>
</body>
</html>
`;
}

function redirectPage(file: string, html: string): string {
  const title = html.match(/<title[^>]*>([^<]+)<\/title>/)?.[1];
  const canonical = html.match(/<link[^>]*rel="canonical"[^>]*href="([^"]+)"/)?.[1];
  if (!title || !canonical?.startsWith(OLD_SITE)) {
    throw new Error(`${file}: no title or canonical link to redirect from`);
  }
  // The directory form, so GitHub Pages does not add a redirect of its own.
  const target = NEW_SITE + file.replace(/index\.html$/, '');
  // The script runs first and keeps the query and #section, which the refresh
  // would drop. The refresh is for browsers and crawlers without JavaScript.
  return page(
    title,
    `<link rel="canonical" href="${canonical.replace(OLD_SITE, NEW_SITE)}">
<script>location.replace(${JSON.stringify(target)} + location.search + location.hash)</script>
<meta http-equiv="refresh" content="0; url=${target}">`,
    target,
  );
}

/** Served for any other path, such as an old link to a page that is gone. */
const notFoundPage = page(
  'Page moved | go-zenon-v1',
  `<script>
if (location.pathname.startsWith(${JSON.stringify(OLD_PATH)})) {
  location.replace(${JSON.stringify(NEW_SITE)} + location.pathname.slice(${OLD_PATH.length}) + location.search + location.hash);
}
</script>`,
  NEW_SITE,
);

const files = (await fs.readdir(BUILD_DIR, {recursive: true})).map((f) => f.split(path.sep).join('/'));
let redirects = 0;
for (const file of files) {
  const fullPath = path.join(BUILD_DIR, file);
  if (file === '404.html') {
    await fs.writeFile(fullPath, notFoundPage);
  } else if (file.endsWith('.html')) {
    await fs.writeFile(fullPath, redirectPage(file, await fs.readFile(fullPath, 'utf8')));
    redirects++;
  } else if (file.endsWith('.md') || (file.endsWith('.txt') && file !== 'robots.txt')) {
    await fs.writeFile(fullPath, `The go-zenon-v1 docs have moved. This file is now at ${NEW_SITE}${file}\n`);
  }
}
// Scripts and styles that only the replaced pages used.
await fs.rm(path.join(BUILD_DIR, 'assets'), {recursive: true, force: true});
console.log(`Redirected ${redirects} pages to ${NEW_SITE}`);
