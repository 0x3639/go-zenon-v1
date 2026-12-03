import type {ReactNode} from 'react';
import Head from '@docusaurus/Head';
import useBaseUrl from '@docusaurus/useBaseUrl';
import useDocusaurusContext from '@docusaurus/useDocusaurusContext';
import {useDoc} from '@docusaurus/plugin-content-docs/client';
import Metadata from '@theme-original/DocItem/Metadata';
import type MetadataType from '@theme/DocItem/Metadata';
import type {WrapperProps} from '@docusaurus/types';

type Props = WrapperProps<typeof MetadataType>;

export default function MetadataWrapper(props: Props): ReactNode {
  const {siteConfig} = useDocusaurusContext();
  const {metadata} = useDoc();
  const mdPath = useBaseUrl(`/docs/${metadata.id}.md`);
  const mdAbsoluteUrl = `${siteConfig.url.replace(/\/+$/, '')}${mdPath}`;

  return (
    <>
      <Metadata {...props} />
      <Head>
        <link
          rel="alternate"
          type="text/markdown"
          title={`${metadata.title} (Markdown)`}
          href={mdAbsoluteUrl}
        />
      </Head>
    </>
  );
}
