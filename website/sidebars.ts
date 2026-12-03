import type {SidebarsConfig} from '@docusaurus/plugin-content-docs';

const sidebars: SidebarsConfig = {
  docsSidebar: [
    {
      type: 'doc',
      id: 'intro',
      label: 'Overview',
    },
    {
      type: 'category',
      label: 'Getting Started',
      collapsed: false,
      items: [
        'getting-started/installation',
        'getting-started/running-a-node',
        'getting-started/pillar-validator',
      ],
    },
    {
      type: 'category',
      label: 'Architecture',
      collapsed: false,
      items: [
        'architecture/package-dag',
        'architecture/storage-and-pipeline',
        'architecture/concurrency-and-ownership',
        'architecture/p2p-sporks-and-consensus',
      ],
    },
    {
      type: 'category',
      label: 'Reference',
      collapsed: false,
      items: [
        'reference/json-rpc-api',
        'reference/embedded-contracts',
        'reference/cli-and-config',
      ],
    },
    {
      type: 'category',
      label: 'Developers',
      collapsed: false,
      items: [
        'developers/go-zenon-v1-vs-zenon-rs-architecture',
      ],
    },
    {
      type: 'category',
      label: 'Verification & Testing',
      collapsed: false,
      items: [
        'verification/bend-formal-verification',
        'verification/mixed-testnet-fuzzing',
      ],
    },
  ],
};

export default sidebars;
