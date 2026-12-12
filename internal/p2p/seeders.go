package p2p

// DefaultSeeders lists all 12 Mainnet Legacy DevP2P seeders verbatim from spec/08 §1.1.
var DefaultSeeders = []string{
	"enode://142031953ebc6209604418654b3bd0c7ba61ffb588eba6ab717bc4f3234b9c05846126310afaa6ac1633b076e76cd160106f23e5200597cee2cabfb93068c709@178.18.250.224:35995",
	"enode://895a7ad858af86a0f85578d549a41b35b8565da2833a3731e6605f2efbc90c08d7a12d44f808729d703ef14f99034e57c7261d1808a021810316ecd5b9153410@135.148.121.53:35995",
	"enode://11c31b91530e839225803adf857a027edb9dd9f61217e58231335bb0d4d6c2dcdc0e03f8d60017ac19493b8aae2cefcc430c26a463142d372df9cb45f22461a2@161.97.106.183:35995",
	"enode://0c5213f89c748aab5c39e63bdc65bd97bf446a5229e640086e2784217d24731d78ab53ee5316619dc4299ab759304c5859272d35cfab74fd9106753e0db3d14e@135.148.32.194:35995",
	"enode://8da3624a825e9cc3536c6065f06f0dd38c4703bf32299f171a1d0e69d249c887220b875e1a82a38f8ecb37971d6c6d7741889abe942a1ddef75ac9dce3aa0575@62.171.148.56:35995",
	"enode://db3de09472c37eb7ce6a73e161705534719cc59e589873950d187b301ed66232a47508167a97e2ea938c64a36b15ff6465ac912f84a8f817e69da975dd927100@167.99.45.34:35995",
	"enode://916aa48165071bf1e86bc4bca272c86e092e981d210b3d7a29b099bdbda1aec362f7e085e603c3ae6a25833b44000519658e8aaa72c9ad13477a2a548ebb62ad@167.99.47.146:35995",
	"enode://e65a83e5c4b3976f80b60ce39cb461fbfffa00b3d7390c654e30816713e6567e907aeb75c59130fb4369879ad6e072ff507cd7fe4a020c8ac6732ed61024915c@178.18.250.182:35995",
	"enode://2155ec9ee05593174451fa0109224f590b039811748274ea754eff2d541c6831cec4c4ab33184e0482e249c245707f88c2588722ca329556f19bfbaf8560be72@5.9.153.75:35995",
	"enode://0316e6152bed5773850c72a79a8eed9c4dd72966d6f5101e860fa73da6c9a064701964cf3e0a09420a60c38000497af4c43c0e1374bfe5120dee0180f7bc30ed@51.81.209.53:35995",
	"enode://a0cd4a6f5dc207a00e04ab115f2c76aeb7a09059a4b0a25906734e5f094d847436fc500f809ccf32df471a2cfed62e9be7b446b21abd971312bb9e176c548dd8@135.148.149.29:35995",
	"enode://58fd515a50e3b9b68322a87ad3b262ca74441e1dd41012aa851f82d76159fab1d071c78c993e2be9d50f86bd4dd951e779df58d5b19d3631c75087bf1fba475e@178.18.251.111:35995",
}

// DefaultBootstrapPeers is the default list of libp2p bootstrap multiaddrs (empty by default, spec/08 §1.1).
var DefaultBootstrapPeers []string

// DefaultPQSeeders is the default list of Post-Quantum libp2p bootstrap multiaddrs
// (/ip4/<ip>/tcp/35995/p2p/<Qm...>, 34-byte SHA2-256 ML-DSA-44 peer.IDs), merged
// into Libp2p.BootstrapPeers whenever the node uses a PQ P2P identity (UsePQIdentity
// or post-LegacyCryptoSunsetSpork). Empty by default like DefaultBootstrapPeers until
// Mainnet seeder operators publish their authenticated ML-DSA-44 multiaddrs.
var DefaultPQSeeders = []string{}

// ParseDefaultSeeders parses and validates all 12 Mainnet DefaultSeeders.
func ParseDefaultSeeders() ([]*Enode, error) {
	out := make([]*Enode, 0, len(DefaultSeeders))
	for _, raw := range DefaultSeeders {
		e, err := ParseEnode(raw)
		if err != nil {
			return nil, err
		}
		out = append(out, e)
	}
	return out, nil
}
