import type {SidebarsConfig} from '@docusaurus/plugin-content-docs';

const sidebarsSpec: SidebarsConfig = {
  specSidebar: [
    {
      type: 'category',
      label: 'Clean-Room Rewrite Spec (01–10)',
      collapsed: false,
      items: [
        {
          type: 'doc',
          id: '01-PERFORMANCE-FORENSICS',
          label: '01 · Performance Forensics',
        },
        {
          type: 'doc',
          id: '02-ARCHITECTURE-AND-SECURITY',
          label: '02 · Architecture & Security',
        },
        {
          type: 'doc',
          id: '03-CRYPTO-TYPES-AND-ENCODINGS',
          label: '03 · Crypto, Types & Encodings',
        },
        {
          type: 'doc',
          id: '04-CONSENSUS-POW-AND-CHAIN',
          label: '04 · Consensus, PoW & Chain',
        },
        {
          type: 'doc',
          id: '05-VERIFIER-AND-VM',
          label: '05 · Verifier & VM',
        },
        {
          type: 'doc',
          id: '06-EMBEDDED-CONTRACTS-CORE',
          label: '06 · Embedded Contracts (Core)',
        },
        {
          type: 'doc',
          id: '07-EMBEDDED-CONTRACTS-EXTENDED',
          label: '07 · Embedded Contracts (Extended)',
        },
        {
          type: 'doc',
          id: '08-NETWORK-SYNC-PILLAR-RPC-CLI',
          label: '08 · Network, Sync, Pillar, RPC & CLI',
        },
        {
          type: 'doc',
          id: '09-BEND-FORMAL-VERIFICATION',
          label: '09 · Bend Formal Verification',
        },
        {
          type: 'doc',
          id: '10-CLEAN-ROOM-REWRITE-PLAYBOOK',
          label: '10 · Clean-Room Rewrite Playbook',
        },
      ],
    },
  ],
};

export default sidebarsSpec;
