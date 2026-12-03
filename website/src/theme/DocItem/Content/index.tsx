import {useState, type ReactNode} from 'react';
import useBaseUrl from '@docusaurus/useBaseUrl';
import {useDoc} from '@docusaurus/plugin-content-docs/client';
import Content from '@theme-original/DocItem/Content';
import type ContentType from '@theme/DocItem/Content';
import type {WrapperProps} from '@docusaurus/types';

type Props = WrapperProps<typeof ContentType>;

export default function ContentWrapper(props: Props): ReactNode {
  const {metadata} = useDoc();
  const mdUrl = `${metadata.permalink.replace(/\/+$/, '')}.md`;
  const llmsTxtUrl = useBaseUrl('/llms.txt');
  const llmsSpecUrl = useBaseUrl('/llms-spec.txt');
  const llmsFullUrl = useBaseUrl('/llms-full.txt');
  const [copyState, setCopyState] = useState<'idle' | 'copying' | 'copied' | 'error'>('idle');

  async function handleCopyMarkdown() {
    if (copyState === 'copying') {
      return;
    }
    setCopyState('copying');
    try {
      const resp = await fetch(mdUrl);
      if (!resp.ok) {
        throw new Error(`HTTP ${resp.status}`);
      }
      const text = await resp.text();
      await navigator.clipboard.writeText(text);
      setCopyState('copied');
      window.setTimeout(() => setCopyState('idle'), 2200);
    } catch {
      setCopyState('error');
      window.setTimeout(() => setCopyState('idle'), 2500);
    }
  }

  return (
    <>
      <div className="znn-llm-bar" role="region" aria-label="LLM-friendly Markdown tools">
        <span className="znn-llm-label">
          <span className="znn-dot" aria-hidden="true" />
          LLM-READY
        </span>
        <div className="znn-llm-actions">
          <button
            type="button"
            className="znn-llm-btn znn-llm-btn-primary"
            onClick={handleCopyMarkdown}
            disabled={copyState === 'copying'}>
            {copyState === 'copied'
              ? 'Copied Markdown ✓'
              : copyState === 'copying'
                ? 'Fetching…'
                : copyState === 'error'
                  ? 'Copy failed — open .md'
                  : 'Copy for LLM'}
          </button>
          <a
            className="znn-llm-btn"
            href={mdUrl}
            target="_blank"
            rel="noopener noreferrer">
            Raw .md ↗
          </a>
          <a
            className="znn-llm-btn"
            href={llmsTxtUrl}
            target="_blank"
            rel="noopener noreferrer">
            llms.txt
          </a>
          <a
            className="znn-llm-btn"
            href={llmsSpecUrl}
            target="_blank"
            rel="noopener noreferrer">
            llms-spec.txt
          </a>
          <a
            className="znn-llm-btn"
            href={llmsFullUrl}
            target="_blank"
            rel="noopener noreferrer">
            llms-full.txt
          </a>
        </div>
      </div>
      <Content {...props} />
    </>
  );
}
