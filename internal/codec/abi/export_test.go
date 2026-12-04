package abi

// HeadSize exposes Arguments.headSize to the external abi_test package.
func HeadSize(args Arguments) (int, error) {
	return args.headSize()
}
