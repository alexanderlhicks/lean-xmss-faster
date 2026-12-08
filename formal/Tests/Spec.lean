import Tests.Vectors
import Scheme.Spec

/-!
# The scheme on the vectors of the Rust signer

The scheme of `Scheme/Spec.lean`, run over Keccak-f[1600], on vectors of leanVM's `crates/lean_xmss`
(checked byte for byte against `evm/xmss.py`): the seed `80 81 … 9f` and the message `d0 d1 … ef`.
The Rust signer signs with pruned keys, keys over a range of leaf indices whose public parameter binds
the range and whose tree holds surrogate nodes outside it; the specification's verifier takes them as
any other key. The vectors: signatures of pruned keys over the leaf indices `0..=1023` and
`2^32 - 3..=2^32 - 1`, signatures that only the sum check or only the root comparison rejects, parts
of the specification's key generation, and a signature of `sign`.

`#guard` evaluates the interpreted code of the scheme: one Keccak-f[1600] call costs about 1.6 ms,
and the one evaluation of `sign` (`2^10` one-time keys rebuilt and 537 attempts, about 315,000
calls) takes nearly all of the module's 9 minutes.
-/

namespace Tests.Spec

open leanXmss leanXmss.Spec leanXmss.Model OracleComp OracleSpec

/-- The model's oracles answered by Keccak-f[1600] (no coin and no inverse call is made). -/
def keccakF : QueryImpl RandomPermutationOracles Id
  | .inl n => (0 : Fin (n + 1))
  | .inr (.forward x) => Keccak.keccakF1600 x
  | .inr (.inverse y) => y

/-- A computation of the scheme, run over Keccak-f[1600]. -/
def run {α : Type} (x : Perm α) : α := Id.run (simulateQ keccakF x)

def seed : Bytes := (ramp 32).map (· + 0x80)

def message : Bytes := (ramp 32).map (· + 0xd0)

/-- `S`, the hash of the tag and the seed: every key of the seed derives from it. -/
def S : Bytes := hex "5cc57dbbe621865e564524b7e447e2b88ba452bc6014a9047c2751f57014dde7"

/-- The verifier's steps without the length and sum checks: the digits' sum and the root reached. -/
def rootOfAnySum (pk m sig : Bytes) : Perm (ℕ × Bytes) := do
  let P := pk.drop N
  let e := ofLe (sig.take 4)
  let x := digits (← digest P e m ((sig.drop 4).take N))
  let values := chunks ((sig.drop (4 + N)).take (V * N)) N
  let ends ← values.zipIdx.mapM fun (value, i) ↦ chain P e i value (x.getD i 0) (W - 1)
  let top ← climb P (← leaf P e ends) e (chunks (sig.drop (4 + N + V * N)) N)
  pure (x.sum, top)

#guard run (schemeSeed seed) = S

/-! ### A signature of the pruned key over the leaf indices `0..=1023`, at `677` -/

def lowPublicKey : Bytes := hex "5ce25b51b9cad1f2ebc7388b4fce01a85046796c4452f705ba62da95687d1da31e94b410"

def lowSignature : Bytes := hex (
    "a50200007ac3887af6d6828a8d989ec7a5aa0bdfb3eb1c311d851fc00760af8ac14409f30398b51582a49c1848f671ed" ++
    "ce1370285b53f9baa80de89e4241893a4c634882016b4b6ec06c4f738897d0ac047673964345b3908c729d2b966d16f0" ++
    "c73277c3c983ea4d2318bec4330d75ac9f99f3356bd92a0fdc9f28ca923461c63fcd672cd4d5b1b3611992ec676a0738" ++
    "b8e82e6423fba0b228e4aff5006cab19c824ec4947890bd8855de0a689737dfb11b15d1e673f5fb3e103a5f253a3f584" ++
    "3b2feca7038b98560733a21bfa78392c217181c13acbc6b7a877078fd54b3c2e10a4b36eb0fabacf29bbfb8343bc8dad" ++
    "4bc9ff7e4a60fbfc264f9964048dbc5232cfbcd465df7d94946064cfa2aaf0762fae4fac7186b7738702bc5f80362147" ++
    "699efc81a68cdd7d614d7a92c3601d9462a502a55af806a17ed7b9386ca6df0a8be93538ddbf661388fce477e29a0fca" ++
    "9187c89d06ec34bce5d3911f563f4a30c8af2b0700976e3fe59fdd30863acd47ec82a26f656024f303f81510f0e96709" ++
    "38a2a92f27da2845515765e031623f184c6c77dc098b2b190dab19ec63b78f8ec6e68ccf53f293fe871680dbd252021a" ++
    "caa3dd099b1418c6076f3c9a5b6d9589c593021cf8d5a510327b011b84a75cc27e8a2b84e7fc4176124ee55fa2daf89a" ++
    "5d3d914de11ada1683e4654a2d6d97e898a2c5eb5bbe2beded4bf3994eefcfffe0ae910628878548eb4a20760b26b393" ++
    "1c2fbf1f72818810457307c0b37002614aff6f311f02f5b551fd2741a0a1651f6dffa886bb1884dba041670f4382cc80" ++
    "f52780cf3c957417f20307af3d5159021b3e07ea9fb12a0543631f7d9ba6ad06950cbcb89d9b301274d32ff73a512a75" ++
    "300db605d7d4b44b6cb317b34fb0ca687b2a62e00c7801bc710b9dac391347795d17b03e78ebaf7f4a461990db4c04f6" ++
    "6c736b47f5c82e0690ce1afadcd9c57492d3aa87fb1b9d71a586bfa2c498c03cf637d87f575110bdc9559a5205c86cd9" ++
    "58f600c90bd9c0a71cf28f172c04fe57a262c3788c6a04243da8c03a5dd3ec80ef15f4561ad58f95de3ceae1b58eb336" ++
    "a19ace42624fda38cab5978cebae6aa98e52ad6e00abeb3e2f86bc5083d6f8d8d2fa3588f4a34827932bf100de62280e" ++
    "818f83ab101e47b983482e897d12085439a39cad21268a844afe187bce9a8aa50ca4ad3d58cf43003a029f0c9b4813f0" ++
    "fd14f552c600b5245cb774a59666f8a26726607d47e3cf1391e1f791b970c2b4b39a4f0cfd23a15d271553db650daf75" ++
    "d03aadaad09a4a19d360dca5e0578ec0df45011e32bc5cc824c6a23d5c1a06ec41bca4ac7b7cea1623ce796384510310" ++
    "41b242a2c4d33b12f044eb1a3bc4824b1f7627ac2e7658c947b95bf3aad38817f7d56d4f24b95f0e0c3631c65e528d24" ++
    "e6d98936508ee3a4071da1726bc7cdb3213058263097fbb1928f2959ba7eee73cbf6db7a17a19f8eb22dc6bf70943a6b" ++
    "876086c16716a812ddfb9b1aab434af3a5d9c6cdddc678fa56e34177bb62a58bf4e8f36dafbd5b58fe8e73c18e98d3d9" ++
    "6fac1f6c84ef148c266df00b638fad1f2e9fb7ae0adce2658f28e14d648a3baf89bc933956ef7c3dc681ba8f02b55a33" ++
    "ea65a4ec3399a056118c7e5d6ac96c37a8bf8d4a7c0e83edefa3e1b7ddac89aa22e83cafd566593a8d5f23a157399948" ++
    "deb4eec009ae3121045195076f2a906b5433567dcce45db55b913fe856c2f016b8675f93d301fee6e5dbd40e1e864899" ++
    "20643e4dd1f7eee2791d4c56c3e124719517e126f266f41e0fe665e58004bae8cfb4fac4421acfb2b5e0209d78a7634e" ++
    "7d64fdfa4e20b5c8768ab81cba37dc6980a26fff81ae4b6a7c5bab0b35989df1723eea30fd307762dacd8b9616c36371" ++
    "d2d728253f0b8928ce8ff8f2e592e79b0e9e5a7108f314931af7a70adedf348366edc2c117f97bebf1d3e7fc500e90c2" ++
    "bc019b03e1d48a0cea6e58bf5535d60a16d39629cdd5453ec5d590d9ef168587b5b1f65e861c0a34cbc646597a0588ee" ++
    "32954dc3aa535656649f3e6ef601ae02c1e029316fb18ec2d10e10b0be07d917a2192fc32e5c10201f2e710c9121ac4e" ++
    "093d17ad1c515f85533af5ec0c0c9d957d7e4a446ad51b127ee66c9e4499ce0cba440cca1f7b6dcfbc37f9ce6ea09fae" ++
    "7c7a4875202b10ddf72ba84ae1ecc90d633cd40c8ce7b1719c709bf5c1ef66792c889a47ae7449e3c60f85ab72f570aa" ++
    "5bfbe59753269a4de1edd94fef8d8ff70d1cbbfdabdd1b047ca33d092cd8402585c5c4c57c93d132b00ffe38e210abe5" ++
    "8c17e650edd5a6d6cbc138b0104a47e88a8ca353deb53b1b3d443b47d98dc348ec3c86408763b01e80f25605d75f2521" ++
    "46b787c96f46c51e7b4ebd7e4dba1d24b2e8a81aad37d0c529a477cbabf73434d57388c75663b10e07125825177a81ab" ++
    "fb52af4545034836697a16cd920cea8d5a1df98be38035e1441be8d5aaf551e6218fec90c6a6c7242a9f664adb55ebd2" ++
    "e24a4a6d8ad5dbbd6c3fd587807c812b1aab1ad3b69d4732ae7c50733619910e7b12145ff8a5017c282251d834882362" ++
    "548b20f3287870be1f189f7ceb46542ad6e7b4876941281cc665a011af4a2baabebdb28a3a15cad0c5580e86eabbbffe" ++
    "6de1bac976df431823594271aec5fbd9136b76612225")

def lowP : Bytes := lowPublicKey.drop N

#guard SIG = 1894 ∧ lowSignature.length = SIG ∧ lowPublicKey.length = 2 * N

-- The pruned key's parameter binds its range: the specification's `parameter` with `1023` for `2^32 - 1`.
#guard run (th (List.replicate N 0) (adrs PARAMETER 0 0) (S ++ le 4 0 ++ le 4 1023)) = lowP

#guard ofLe (lowSignature.take 4) = 677

#guard run (verify lowPublicKey message lowSignature)

-- Rejected: another message; one bit flipped in the randomizer, in a chain value, in the path.
#guard !run (verify lowPublicKey message.reverse lowSignature)

#guard !run (verify lowPublicKey message (lowSignature.modify 4 (· ^^^ 1)))

#guard !run (verify lowPublicKey message (lowSignature.modify 100 (· ^^^ 0x80)))

#guard !run (verify lowPublicKey message (lowSignature.modify (SIG - 1) (· ^^^ 1)))

-- Rejected: the leaf index changed to `676`, and to `677 + 2^31`.
#guard !run (verify lowPublicKey message (lowSignature.modify 0 (· ^^^ 1)))

#guard !run (verify lowPublicKey message (lowSignature.modify 3 (· ^^^ 0x80)))

-- Rejected: one bit flipped in the key's root, in its parameter.
#guard !run (verify (lowPublicKey.modify 0 (· ^^^ 1)) message lowSignature)

#guard !run (verify (lowPublicKey.modify N (· ^^^ 1)) message lowSignature)

-- Rejected: a signature, a key or a message one byte short or long.
#guard !run (verify lowPublicKey message lowSignature.dropLast)

#guard !run (verify lowPublicKey message (lowSignature ++ [0]))

#guard !run (verify lowPublicKey.dropLast message lowSignature)

#guard !run (verify (lowPublicKey ++ [0]) message lowSignature)

#guard !run (verify lowPublicKey message.dropLast lowSignature)

#guard !run (verify lowPublicKey (message ++ [0]) lowSignature)

/-! ### A signature of the pruned key over the last three leaf indices, at `2^32 - 1` -/

def highPublicKey : Bytes := hex "bda04e65aafac905d385e81f9b5f46e54c47694e54c6686c7a2388269bb5c43a038ed68e"

def highSignature : Bytes := hex (
    "ffffffffe8088ab81c2a7548208ae3e3a274c04fcc99ad3c287aa9a48e0c7ef4de5d1147762e74a273008484fb7d948f" ++
    "96dcd7f92a26c2f5eed305852f382ef7f944329fbf1118b346c33800b0f028abb6fa3db7d1141c575ab686bd4935e17e" ++
    "63d56caaad770d0952145ca7085fe4e3e805e983c3d3e33ca84d13a5e933979d80ac628686780b5363d8f69cbcbb5557" ++
    "6ff4efdfb67c00a431e74733992958b1cfb463f34f530ab01f113a01b8225c579fb22fb8fe9372404e1130cac08ac9d9" ++
    "787112392f0300a270b2875b0f7a3a288dd18ef36b56f8749b59d107b7de620f62bbc31543ba197b71f0da9a793a311d" ++
    "5863f3063555f5dd294b3bfc59e7a208253d0791603016b0548653876ae2fd0f6cd92cb56729c1c4e4acf216077b26c2" ++
    "da16c981e8d0dd0a7e8edfeee2a748e94d3017af97ca763ab955a3e2670d79a579557042a76925e365155ac23fda3888" ++
    "af788e9cedad9ed7e134d7af1ae71ac390f89a5f1b2ad15e727ac983861894f6448153468da0106b8819786db7cc4b23" ++
    "41fee6a025b72e974a6ed14199bc6fddf81ab40b5afc206d2d6bfb9a4836808110c2f96b25c970844012d7ff12d2355e" ++
    "5da305b4a697cb784e05ada925afe08fcb48b53141d93cc9e878c8634239875c67f32dd335f2831b831e6406c727cb56" ++
    "220bb6732125cc9d401466b3eaecb9c37334de0b82f17543d527d25a3d24eadcf7b80e89fd109124f093e28ad55a1051" ++
    "94f2b51a23b09e4767fbbaeea4028768d8738c2e2c43b57b1b8ee0f762ff895a8cb0fe60e113eed3a1259feb285dae87" ++
    "9a950fd457744918b6707b9bb58fe279959639179541bf63133afa21792c6884c922243cbf82d73ee16e2e3d155c882b" ++
    "2d05ef2d93bbabebedfb1b45762b8a6a91b0973523cc34cf3615178e456b040b13a2917b34e2bc0afffae2b107927549" ++
    "b2df14bd4ac06c4669d1766b4b8d6dadaceb6937be24093c709b440422ed3d43b50701c15f90a82b74831e934d50a072" ++
    "383f3c3f8bc73ce92419f519c0f18bed231fe791b4abd53d92c648c08ece5db4323cb5552e0c68b0ac9ab73b9e96c766" ++
    "855b7b5b96d21e4149bf0375f17e75a6037260166a9f371daa46c9a4540cf12edf54c70614b81db0c3be3108b5b75807" ++
    "5f5c88f82e6495d0753629f619d4a2424fe5afec02ba9972b4b45f74eaed60f91446ae890eb734738aa5945a2387a2a1" ++
    "1464cb94c0f8c8bd76bfdbdd7165c8e4169faf965e055bcec63ca15255223a607b29d85f6aeb24746a6648b94378e357" ++
    "ce6530bdeb45f750cd751b7cf09427cf58d3f70d513b66bd017149bb8c24fa2b20973edc4e20e99f50ca7b17e297ef32" ++
    "6a5cc48f1cda1cbf934911b4b751ba888eb9566e0427d9220e6d2a29116ebbed21582e9fb3da7dfcfc82563cc43ad480" ++
    "35c1af81880eef970eb528f68861446c0ac5eb47690e8ea3d5b2901ca4f01710d89d62e520a634611f00d1a8c4426f1f" ++
    "c27e958f2b3595dbe68e371f094cea6c9a25e31d31d96698ef31c83c042d52a98572d893bbd12378e0ad50e8cc32f64f" ++
    "7208a690a413a42520ee1b7c89b6a6d0fdcd7a64255eb493c11d5da9d7497f43084678671012f24819f51f8c35c76176" ++
    "d20abd6e4b67f52031741ee65e39bb46fdd2e4be2d1b5058cf63d7dfb67a3d266b15510398269969423e1cdf7fb67fe4" ++
    "7092c6b1e1984d418d628b807ed250f788975b153251cc687169f19658e57496109632bfbfdf2f9ac945fb60be1eb623" ++
    "270a6ca19320f4933273b92197237faddb0a7e5d3adbcbbd80363a6f1cc497ba36c9ef9966d3a6e2ae4be6eb375f6dd4" ++
    "cec542a7ab8031fe14f847c193cac7946881b6a33ace48a666b92e23e8211bbb0e280cf9bb393677e52ed6531323a64a" ++
    "0a4256dd156dcde68543744010ad4be5cb34f1c449151941b05a281c91043cadc4964315ff902617fb25b4e23bdce72c" ++
    "0c3c0041f912508b4ec43868a02896a4fcf7825a96ec32cf967546c57845b7d03aae5ecb67b66a2c3f8265d42fe48d6c" ++
    "59ed3d7165931e344fdb34539779b1e5c19a8a41a2dbf9a7bc630cadccc60b71b7592f7c31e16a0be26889143d3ce5bc" ++
    "7a4d9355c4c6236b30e3c67af54881cbee673fc720f218af7bfbe9f4f3652ac447f169c815eac4353c5adec8f22c31cc" ++
    "0b2d74d6fa25d73e2ab83a5c114e1e52b7291bcc922f9498d90fd7893fb1cd1aae955e17dce44d4a82cf483117599183" ++
    "c80d8a53d0b59342eeebe8003ea58aa9a59a0c0fbb9fa4bc62d0bcb877eebc53c50c330cf6be93816bfee2ad7715152e" ++
    "0eb70f9e4299290f02edb72d3555f803b89bc4461ed4a3f1c3416998e4a272be351c76631da5e82ecb5eb2fc583204f7" ++
    "d969e8f4d0c2b1299c024117599c5594765db31b47a78ba7acf83a40430c7016fd80c6e0b342af0df825c006159bfe31" ++
    "f4f743e07642ea19b5ddd3cc681f7e12fc7e1de4ecd831b7119032a3ab0963644293a2bb19c04bff7c6f7f894f73791f" ++
    "7cf59911c28d8a311993afe6f298da148675b7516493d51a9f40c327c0719fe7f53db6616af96b4f429ec6bf84f0cf57" ++
    "63452f45234f17348abc4ae70bb62a0284dbd2df8b12c12266c34a969dbee402490af5b485220614a4f237a3c44960bb" ++
    "34185afc10193c2505f87ee2bb564f3d21bac8bae19e")

def highP : Bytes := highPublicKey.drop N

#guard highSignature.length = SIG ∧ ofLe (highSignature.take 4) = 2 ^ H - 1

#guard run (th (List.replicate N 0) (adrs PARAMETER 0 0) (S ++ le 4 (2 ^ H - 3) ++ le 4 (2 ^ H - 1))) =
  highP

#guard run (verify highPublicKey message highSignature)

#guard !run (verify highPublicKey message lowSignature) ∧ !run (verify lowPublicKey message highSignature)

/-! ### Digit sums `T - 1` and `T + 1`: only the sum check rejects -/

/-- `highSignature` with the randomizer replaced by the first from zero whose digits sum to `146`,
and the chains opened at those digits (Rust's `randomizer_of_sum`). -/
def sum146Signature : Bytes := hex (
    "ffffffffcc99020000000000000000000000000000002b24f9ccab86db184474dd5f038c3ed7d4c939e2a99f5e8ba3b9" ++
    "713a8d528c34b8ced860cafb9842ad91a9759025481ee0e4948001f5e33f1b612172bb460ea3124fc4ab8f014db5e17e" ++
    "63d56caaad770d0952145ca7085fe4e3aab853b3427461a50e3bac5a951f5f60a819fae7d3786c8a459c6dc9bae21f6b" ++
    "c8d0a39bb67c00a431e74733992958b1cfb463f34f53cdd4fcbf4f71e05a9c869662ff3608a540594e1130cac08ac9d9" ++
    "787112392f0300a270b279c49e46ceeabee7f9001933c65f74b7dbf70633ed16cab1d6f5a9e64244c2e7f0d54f749dae" ++
    "219f4cb9b0e386513900bc6cc3d4897c253d0791603016b0548653876ae2fd0f6cd9efc1e39f86acc30d8707caccc2e9" ++
    "81c4b04f7574ad41ee421d61782784fec77cd2c7fd00c68e392b2759971d167fd22a2f073bb2ba2165155ac23fda3888" ++
    "af788e9cedad9ed7e134968f828b02e5638213f8fe236f4dc0bf1146861894f6448153468da0106b8819786db7cc4b23" ++
    "41fee6a025b72e974a6ed14199bc6fdd337a706f5b221c42b5297aff4c880cb783bdf96b25c970844012d7ff12d2355e" ++
    "5da305b425c906c3f1ece45df031271db5bc76362c80c84d3665f7596c8ab90bcb7dc5fa965d1b5d42887753114aae66" ++
    "de041f526c5c2d90ec9688a21f2f5962888889e24738f74a77c7eb9f05d45a4dd07c713b545f81965978a09e0051dc1f" ++
    "0ac02108c25ef0a7b390a70050f5631a19d110762ec6f3639abfd679e9b661718a2fd15f188ee54e8ee632fbf020d100" ++
    "8d917137d1dd8a6adf61e194ddf16e7087d072e45f68bf63133afa21792c6884c922243cbf82d73edff9ca3318b92da1" ++
    "702a18d0c2378a9262504f3ef02c179f70dcd07c785ff1ab3283f744456b040b13a2917b34e2bc0afffae2b107927549" ++
    "b2df14bd4ac06c4669d1766b4b8d6dad59c1240e5f5263765d6b10721beff018bbdaa2e140b34f22ff38839ea4648d54" ++
    "6faf0e54effe35f6f60dbc80ce621304f6d4ebf412c9d4dd76560ee85fb6d82e7d63dfa231974ee90f9ede0e38bf727a" ++
    "fa5e986c114efca2a06afec4e877feb923cbf79b3e03696fea132b8a646f31768e51aa078dcaa9e3b5b7cd77ff615807" ++
    "5f5c88f82e6495d0753629f619d4a2422c332706eee5517855218867c2b9db8bb6a8b302cc8852c909806b338186ea92" ++
    "6de86d711beb9ed1b4adf6feea1982394cfb68e79937ba9982c875c5ee9ad9dbc15fcf1a1028306b1e925c34e6ff8cfc" ++
    "728cbd1e17d1d6094abc1b7cf09427cf58d3f70d513b66bd017149bb8c24fa2b20973edc4e20e99f50ca7b17e297a004" ++
    "d55096b39f0feba99c5e5ddbfc8763028eb9566e0427d9220e6d2a29116ebbed21582e9fb3da7dfcfc82563cc43ad480" ++
    "35c1af813881e1603303c91a04c30c0b0239b4daaf608ea3d5b2901ca4f01710d89d62e520a634611f00d1a8c4426f1f" ++
    "c27e958f2b3595dbe68e6aea1e5ad76392e26fdf830c4e46e0f37948a2721d911a0396f52a4b177482601bab5f991cf5" ++
    "709fdafe495e64e78f9ec101725a67f68fad9bb20651b0fe6a5709049b7add3b48101c6b73f36d423cfe71f2931177f6" ++
    "d6d8c3cb7e93aca9dd60a98264bb88e8be61bf65c01bb15bfeb4dfec1dd669a415cebb9b2d39233b2d9a5c0978d6b4d4" ++
    "c613abf77ec88115d4138b807ed250f788975b153251cc687169f1963dfd436650d689ae4a13a52c0d4f8eacbb408da5" ++
    "0f61ed3893d3487e4574c2a6bdfb623b6e2355ead5825cf12af381cdfa3eabc535c54c28ca3aff46e7f8eaa003316e1b" ++
    "8e66344aab8031fe14f847c193cac7946881b6a33ace48a666b92e23e8211bbb0e280cf9bb393677e52ed6531323a64a" ++
    "0a4256dd156dcde68543744010ad4be5cb34f1c449151941b05a281c91043cadc4964315ff902617fb25b4e23bdce72c" ++
    "0c3c0041f912508b4ec43868a02896a4fcf7825a96ec32cf967546c57845b7d03aae5ecb67b66a2c3f8265d42fe48d6c" ++
    "59ed3d7165931e344fdb34539779b1e5c19a8a41a2dbf9a7bc630cadccc60b71b7592f7c31e16a0be26889143d3ce5bc" ++
    "7a4d9355c4c6236b30e3c67af54881cbee673fc720f218af7bfbe9f4f3652ac447f169c815eac4353c5adec8f22c31cc" ++
    "0b2d74d6fa25d73e2ab83a5c114e1e52b7291bcc922f9498d90fd7893fb1cd1aae955e17dce44d4a82cf483117599183" ++
    "c80d8a53d0b59342eeebe8003ea58aa9a59a0c0fbb9fa4bc62d0bcb877eebc53c50c330cf6be93816bfee2ad7715152e" ++
    "0eb70f9e4299290f02edb72d3555f803b89bc4461ed4a3f1c3416998e4a272be351c76631da5e82ecb5eb2fc583204f7" ++
    "d969e8f4d0c2b1299c024117599c5594765db31b47a78ba7acf83a40430c7016fd80c6e0b342af0df825c006159bfe31" ++
    "f4f743e07642ea19b5ddd3cc681f7e12fc7e1de4ecd831b7119032a3ab0963644293a2bb19c04bff7c6f7f894f73791f" ++
    "7cf59911c28d8a311993afe6f298da148675b7516493d51a9f40c327c0719fe7f53db6616af96b4f429ec6bf84f0cf57" ++
    "63452f45234f17348abc4ae70bb62a0284dbd2df8b12c12266c34a969dbee402490af5b485220614a4f237a3c44960bb" ++
    "34185afc10193c2505f87ee2bb564f3d21bac8bae19e")

/-- The same at digit sum `148`. -/
def sum148Signature : Bytes := hex (
    "ffffffff215702000000000000000000000000000000ad3c287aa9a48e0c7ef4de5d1147762e74a2baa68662f4937011" ++
    "da906c8892bc2f81c6f020cdf02f6de1c9744bab5e298734890ca808312bef1d9df506fce9b05f0392b2b7efd97cddc3" ++
    "1177a3afdb751c4fe2bcb8b224d192bcb4febf50a46edd6f404c0b9a9466246dae81628686780b5363d8f69cbcbb5557" ++
    "6ff4efdfb67c00a431e74733992958b1cfb463f34f530ab01f113a01b8225c579fb22fb8fe93724057a8500ce0e3ff35" ++
    "29ebeb4ec9cb87c7cfb5875b0f7a3a288dd18ef36b56f8749b59d107b9e32213fb56569c9d4316e735bf7d5f74d79dae" ++
    "219f4cb9b0e386513900bc6cc3d4897cc6ef69139412d2c54626d462017610fedef4efc1e39f86acc30d8707caccc2e9" ++
    "81c4b04fc4db57b47a9b23d22f273e8113955534af19b59218603ebd3be8accde2c559f49c817df0fbc321f0eda45954" ++
    "068f2f6b7554568f814afbd3e86b0611181dd8d128d57923271615f8861894f6448153468da0106b8819786db7cc4b23" ++
    "41fee6a025b72e974a6ed14199bc6fdd3669151467f57975a2e268bf05dc9d20ce9ef96b25c970844012d7ff12d2355e" ++
    "5da305b4a697cb784e05ada925afe08fcb48b53141d93cc9e878c8634239875c67f32dd335f2831b831e6406c727cb56" ++
    "220bb6732125cc9d40142a81415b8e9fcbec2523819b7a7d538e77a93d24eadcf7b80e89fd109124f093e28ad55a1051" ++
    "94f2b51a23b09e4767fbbaeea40287682ee12f363303a23a9b041bb2acb85bb74999d15f188ee54e8ee632fbf020d100" ++
    "8d91713757744918b6707b9bb58fe279959639179541bf63133afa21792c6884c922243cbf82d73edff9ca3318b92da1" ++
    "702a18d0c2378a9262504f3ef02c179f70dcd07c785ff1ab3283f744456b040b13a2917b34e2bc0afffae2b1079224e3" ++
    "e794432fcef740b7b1fc5f2978e2f408aceb6937be24093c709b440422ed3d43b507e851decce8416932475a271c7825" ++
    "a7fe3528eaf83f37adb77ac18349fd0e7ce9bc199aa4d53d92c648c08ece5db4323cb5552e0c68b0ac9ab73b9e96c766" ++
    "855b7b5b96d21e4149bffec4e877feb923cbf79b3e03696fea132b8a540cf12edf54c70614b81db0c3be3108b5b702c2" ++
    "40b118988f19f93a23001522cb6fc5a6a24ab5ac85bc18406c614590fee0c59d1c4ab302cc8852c909806b338186ea92" ++
    "6de86d71b0927bc2482179e7edd69668107a608e9e94d7a739797bb044fe798c08cbd2c6038ab4251e925c34e6ff8cfc" ++
    "728cbd1e17d1d6094abc2210c03be9c119a06e501785524f982abcbe2cef9d58f15dacd245dc21f9a9756fa4ac81ef32" ++
    "6a5cc48f1cda1cbf934911b4b751ba88d3c909241f7265a1c075f9e52e7ed5333e34e2511ac6f15e3f307dc1ed66f3f8" ++
    "cebc681d880eef970eb528f68861446c0ac5eb47690e3977248b4c1069771d8e6d320c1f20d5f17e427cb07e33e3e6a4" ++
    "07291996919112e9c0aa1ed775c602b33d685ac35ccbd4ea94a0b645f7822987cdf5b037e02cca3cd8dd8fd4ff7f1cf5" ++
    "709fdafe495e64e78f9ec101725a67f6fdcd7a64255eb493c11d5da9d7497f43084678671012f24819f51f8c35c76176" ++
    "d20abd6ec3ca6ecef76c72a275af102600e56b24cb6e49cd769166e3db94be6d1a9a871d438707b72d9a5c0978d6b4d4" ++
    "c613abf77ec88115d413f05383b0fb38158a3bd29cd09bc8e695489dbd2e4d8be1434def535e13f704f152b600c5b623" ++
    "270a6ca19320f4933273b92197237faddb0a7e5d3adbcbbd80363a6f1cc497ba36c9e63340c470c3e7b1f504508980c8" ++
    "e8d905a5ab8031fe14f847c193cac7946881b6a33ace48a666b92e23e8211bbb0e280cf9bb393677e52ed6531323a64a" ++
    "0a4256dd156dcde68543744010ad4be5cb34f1c449151941b05a281c91043cadc4964315ff902617fb25b4e23bdce72c" ++
    "0c3c0041f912508b4ec43868a02896a4fcf7825a96ec32cf967546c57845b7d03aae5ecb67b66a2c3f8265d42fe48d6c" ++
    "59ed3d7165931e344fdb34539779b1e5c19a8a41a2dbf9a7bc630cadccc60b71b7592f7c31e16a0be26889143d3ce5bc" ++
    "7a4d9355c4c6236b30e3c67af54881cbee673fc720f218af7bfbe9f4f3652ac447f169c815eac4353c5adec8f22c31cc" ++
    "0b2d74d6fa25d73e2ab83a5c114e1e52b7291bcc922f9498d90fd7893fb1cd1aae955e17dce44d4a82cf483117599183" ++
    "c80d8a53d0b59342eeebe8003ea58aa9a59a0c0fbb9fa4bc62d0bcb877eebc53c50c330cf6be93816bfee2ad7715152e" ++
    "0eb70f9e4299290f02edb72d3555f803b89bc4461ed4a3f1c3416998e4a272be351c76631da5e82ecb5eb2fc583204f7" ++
    "d969e8f4d0c2b1299c024117599c5594765db31b47a78ba7acf83a40430c7016fd80c6e0b342af0df825c006159bfe31" ++
    "f4f743e07642ea19b5ddd3cc681f7e12fc7e1de4ecd831b7119032a3ab0963644293a2bb19c04bff7c6f7f894f73791f" ++
    "7cf59911c28d8a311993afe6f298da148675b7516493d51a9f40c327c0719fe7f53db6616af96b4f429ec6bf84f0cf57" ++
    "63452f45234f17348abc4ae70bb62a0284dbd2df8b12c12266c34a969dbee402490af5b485220614a4f237a3c44960bb" ++
    "34185afc10193c2505f87ee2bb564f3d21bac8bae19e")

/-- The chain values of the one-time key at `2^32 - 1` of the high key opened at the digits of the
digest of `message` under the randomizer `R`. -/
def opened (R : Bytes) : Perm Bytes := do
  let e := 2 ^ H - 1
  let x := digits (← digest highP e message R)
  let values ← (List.range V).mapM fun i ↦ do chain highP e i (← secret highP S e i) 0 (x.getD i 0)
  pure values.flatten

#guard [sum146Signature, sum148Signature].all fun sig ↦
  sig.length = SIG ∧ sig.take 4 = highSignature.take 4 ∧
    sig.drop (4 + N + V * N) = highSignature.drop (4 + N + V * N) ∧
    run (opened ((sig.drop 4).take N)) = (sig.drop (4 + N)).take (V * N)

-- The verifier rejects them, and the root they reach is the key's.
#guard !run (verify highPublicKey message sum146Signature)

#guard run (rootOfAnySum highPublicKey message sum146Signature) = (T - 1, highPublicKey.take N)

#guard !run (verify highPublicKey message sum148Signature)

#guard run (rootOfAnySum highPublicKey message sum148Signature) = (T + 1, highPublicKey.take N)

/-! ### A root one bit away: only the root comparison rejects -/

/-- `highPublicKey` with the last bit of its root flipped. -/
def rootBitPublicKey : Bytes := hex "bda04e65aafac905d385e81f9b5f46e54c46694e54c6686c7a2388269bb5c43a038ed68e"

#guard rootBitPublicKey = highPublicKey.modify (N - 1) (· ^^^ 1)

-- The verifier rejects `highSignature` under it: the digits sum to `T`, and the root reached is one bit away.
#guard !run (verify rootBitPublicKey message highSignature)

#guard run (rootOfAnySum rootBitPublicKey message highSignature) = (T, highPublicKey.take N)

/-! ### Parts of the specification's key generation -/

/-- The parameter of the specification's key, over every leaf index. -/
def P : Bytes := hex "6586e904ecf183073dfceee1063e675351b2"

def wotsPk0 : Bytes := hex "7699c0f1fb5b4059fbc56569fc8daf368196"

def wotsPk1 : Bytes := hex "88a8ae4fad3907838a70fea4cc8a21ee08fe"

#guard run (parameter S) = P

-- The start of chain 0 of the one-time key at 0, the one-time public keys at 0 and 1, their parent.
#guard run (secret P S 0 0) = hex "a54c51eda768e8602e17bdaa1da9f5c3db74"

#guard run (wotsPk P S 0) = wotsPk0

#guard run (wotsPk P S 1) = wotsPk1

#guard run (node P 1 0 wotsPk0 wotsPk1) = hex "a49edcbcf580dcda8430ffcff95c6562ffee"

/-! ### Signing with the pruned key over `0..=1023` -/

/-- The node of level 10 above the leaf indices `0..=1023`, from `evm/xmss.py`. -/
def level10 : Bytes := hex "5d45fe844366813dad8b72c4b4df158ef026"

/-- The pruned key's surrogates at index `1` of the levels 10 to 31: the hash of `S` under the
address type 6, which the specification does not use. -/
def surrogates : List Bytes := run ((List.range (H - CACHED)).mapM fun k ↦ th lowP (adrs 6 (CACHED + k) 1) S)

/-- The pruned key's nodes at index `0` of the levels 10 to 32: each the parent of the one below and
of its surrogate. -/
def lowNodes : List Bytes := run ((List.range (H - CACHED)).foldlM (fun nodes k ↦ do
  pure (nodes ++ [← node lowP (CACHED + k + 1) 0 (nodes.getLastD []) (surrogates.getD k [])])) [level10])

/-- The pruned key as a secret key of the specification: level `10 + k` holds its nodes at `0` and
`1`, the top level the root. -/
def lowSecretKey : SecretKey :=
  ⟨S, lowP, lowPublicKey.take N, (List.range (H - CACHED)).map (fun k ↦ [lowNodes.getD k [], surrogates.getD k []]) ++
    [[lowNodes.getD (H - CACHED) []]]⟩

-- The nodes reach the root, and the surrogates are the signature's path from level 10 up.
#guard lowNodes.length = H - CACHED + 1 ∧ lowNodes.getLastD [] = lowPublicKey.take N

#guard (chunks (lowSignature.drop (4 + N + V * N)) N).drop CACHED = surrogates

/-- The base of the randomizer of `message` at `677`: the search starts from it. -/
def R0 : Bytes := hex "62c1887af6d6828a8d989ec7a5aa0bdfb3eb"

#guard run (th lowP (adrs RANDOMIZER 0 677) (S ++ message)) = R0

-- The search of `sign`: 537 attempts, the randomizer `R0 + 536`.
#guard ofLe ((lowSignature.drop 4).take N) = ofLe R0 + 536

#guard run (search lowP 677 message (ofLe R0) 536 0) = none

#guard (run (search lowP 677 message (ofLe R0) ATTEMPTS 0)).map (·.1) = some ((lowSignature.drop 4).take N)

-- `sign` reproduces the Rust signature: the one evaluation that rebuilds `2^10` one-time keys.
#guard run (sign lowSecretKey 677 message) = some lowSignature

end Tests.Spec
