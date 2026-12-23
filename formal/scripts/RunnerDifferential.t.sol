// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity 0.8.39;

import {ILeanXmss} from "../src/ILeanXmss.sol";

interface FileVm {
    function readFileBinary(string calldata path) external view returns (bytes memory data);
}

/// Deploys the assembled verifier (`evm/bytecode/leanxmss_initcode.hex`) and checks each case
/// through the typed interface, which emits the canonical `abi.encodeCall` encoding. `ILeanXmss`
/// specifies a revert for arguments of the wrong length, which counts as a rejection; for the
/// 40 / 40 / 2,264-byte lengths it promises a Boolean, so a revert there is a disagreement.
contract DifferentialTest {
    FileVm private constant vm = FileVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    error Disagreement(uint256 caseIndex);

    function slice(bytes memory data, uint256 start, uint256 length) private pure returns (bytes memory out) {
        out = new bytes(length);
        assembly ("memory-safe") {
            mcopy(add(out, 32), add(add(data, 32), start), length)
        }
    }

    function word(bytes memory data, uint256 start) private pure returns (uint256 value) {
        assembly ("memory-safe") {
            value := mload(add(add(data, 32), start))
        }
    }

    function testLeanCorpus() external {
        bytes memory initcode = vm.readFileBinary("cache/initcode.bin");
        address deployed;
        assembly ("memory-safe") {
            deployed := create(0, add(initcode, 32), mload(initcode))
        }
        require(deployed != address(0), "verifier deployment failed");
        ILeanXmss verifier = ILeanXmss(deployed);
        bytes memory cases = vm.readFileBinary("cache/differential.bin");
        uint256 cursor;
        uint256 caseIndex;
        while (cursor < cases.length) {
            bool expected = word(cases, cursor) != 0;
            uint256 pkLength = word(cases, cursor + 32);
            uint256 messageLength = word(cases, cursor + 64);
            uint256 signatureLength = word(cases, cursor + 96);
            cursor += 128;
            bytes memory pk = slice(cases, cursor, pkLength);
            cursor += pkLength;
            bytes memory message = slice(cases, cursor, messageLength);
            cursor += messageLength;
            bytes memory signature = slice(cases, cursor, signatureLength);
            cursor += signatureLength;
            bool accepted;
            try verifier.verify(pk, message, signature) returns (bool result) {
                accepted = result;
            } catch {
                if (pkLength == 40 && messageLength == 40 && signatureLength == 2264) {
                    revert Disagreement(caseIndex);
                }
                accepted = false;
            }
            if (accepted != expected) {
                revert Disagreement(caseIndex);
            }
            ++caseIndex;
        }
        require(caseIndex != 0, "missing verification cases");
    }
}
