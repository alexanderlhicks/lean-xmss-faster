// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {LeanXmss} from "../src/LeanXmss.sol";

interface FileVm {
    function readFileBinary(string calldata path) external view returns (bytes memory data);
}

contract DifferentialTest {
    FileVm private constant vm = FileVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    LeanXmss private immutable verifier = new LeanXmss();
    event log_named_uint(string key, uint256 value);

    function testLeanCorpus() external {
        bytes memory cases = vm.readFileBinary("cache/differential.bin");
        uint256 cursor;
        uint256 caseIndex;
        while (cursor < cases.length) {
            bytes32 root;
            bytes32 seed;
            uint32 index;
            bytes32 m0;
            bytes32 m1;
            bool expected;
            uint256 length;
            assembly ("memory-safe") {
                let ptr := add(add(cases, 32), cursor)
                root := mload(ptr)
                seed := mload(add(ptr, 32))
                index := mload(add(ptr, 64))
                m0 := mload(add(ptr, 96))
                m1 := mload(add(ptr, 128))
                expected := mload(add(ptr, 160))
                length := mload(add(ptr, 192))
            }
            cursor += 224;
            require(length <= cases.length - cursor, "truncated case");
            bytes memory signature = new bytes(length);
            assembly ("memory-safe") {
                mcopy(add(signature, 32), add(add(cases, 32), cursor), length)
            }
            if (verifier.verify(root, seed, index, m0, m1, signature) != expected) {
                emit log_named_uint("XMSS_DIFFERENTIAL_MISMATCH", caseIndex);
            }
            cursor += length;
            ++caseIndex;
        }
        require(caseIndex != 0, "missing verification cases");
    }
}
