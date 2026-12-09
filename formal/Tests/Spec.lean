import Tests.Vectors
import Scheme.Spec

/-!
# The scheme on the vectors of `evm/xmss.py`

The scheme of `Scheme/Spec.lean`, run over Keccak-f[1600], on vectors of the Python signer
`evm/xmss.py`: the seed `80 81 … 9f` and the message `21 22 … 44`, whose search at the leaf index
`677` stops after 361 attempts. `xmss.py` signs with pruned keys (`keygen_range`), keys over a range
of leaf indices whose public parameter binds the range and whose tree holds surrogate nodes outside
it; the specification's verifier takes them as any other key. The vectors: signatures of pruned keys
over the leaf indices `0..=1023` and `2^32 - 3..=2^32 - 1`, signatures that only the sum check or
only the root comparison rejects, parts of the specification's key generation, and a signature of
`sign`.

`#guard` evaluates the interpreted code of the scheme: one Keccak-f[1600] call costs about 1.6 ms,
and the one evaluation of `sign` (`2^10` one-time keys rebuilt and 361 attempts, about 315,000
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

def message : Bytes := (ramp 36).map (· + 0x21)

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
    "a50200004e2ddba6a2ec1b28b29158630180fb97ef17a23a74ca2cf57863e9c04f7dbb9844eb59d482a49c1848f671ed" ++
    "ce1370285b53f9baa80de89e4241893a4c634882016b4b6ec06c4f730600dfb3ba95baa31c3945fea24a5da82da7833f" ++
    "704854633866ef497555f9ddf34877ac9017ee342b93c2c77faac0df1846d9fc8468a252f65aa051e3594b8c65ec2064" ++
    "eb1da677cb20859c54fca0a62a3ffff552eaed4740f6c70ac0177089820fd276b15e7fa214e9c38ea051a141c9a68220" ++
    "fadf49c20a1b73437e45c7703f1c99b1a27d99cfb11c87a8a4d7ac28c110bd67a3836394bcf5bf6aabd9a620a8fda134" ++
    "59821879be075af37ae6a9433ed88e6332cfbcd465df7d94946064cfa2aaf0762fae7352cf8c06dd0b6b19998cf0bcdb" ++
    "568ca0f1a68cdd7d614d7a92c3601d9462a502a55af806a17ed7b9386ca6df0a8be93538ddbf66131a9bd6ba7c0b0bc8" ++
    "c9cf4e807e86b041a83c56be02348ac5eb41424860993490e95017cd863acd47ec82a26f656024f303f81510f0e96709" ++
    "38a2a92f27da2845515765e031623f184c6c77dc098b2b190dab19ec63b78f8ec6e6306f002ef51a817bf7a36cb51e71" ++
    "0e5c6b709b1418c6076f3c9a5b6d9589c593021cf8d5a510327b011b84a75cc27e8a2b84e7fc4176cec206d23220b69d" ++
    "896e7aeca8781f06eb91654a2d6d97e898a2c5eb5bbe2beded4bf3993f28fdfe3b56c14d682d62646f6478ed029e2a4f" ++
    "7955300326fe7b21477ae00753b672f258555ab7b1c880588bd8576fdfef91ba75a1a886bb1884dba041670f4382cc80" ++
    "f52780cf4f832a66b769523f1699109144c20536d87eb31c070505a48c136dbd548524322f2623a5ba9b68c88a995901" ++
    "d4fd0ff5a750c5dc344617b34fb0ca687b2a62e00c7801bc710b9dac6718ec5a2a7de33c3fcfe409961d7f1218ad04f6" ++
    "6c736b47f5c82e0690ce1afadcd9c5749f6e477ace80d6580005e03c26fb57180d0def8ab9d9129f6141326312d41cbe" ++
    "ede69af5760cbef382c9a65e05310eeeae220a15653004243da8c03a5dd3ec80ef15f4561ad58f95410e36b675f447ca" ++
    "d224962f79e47b68e57374575ac104e1196f291ea1c7bcd374a538db80448a52e68faf39e8c6babf4b4ac184a0e1280e" ++
    "818f83ab101e47b983482e897d120854ddd9b2c2654e3e02a1f777c00016d38c8330ad3d58cf43003a029f0c9b4813f0" ++
    "fd14f5525155dc33ccd63531238e3ebddce4d80259a7ef25bd9add9d628e02d63aa813d8908ae9a19e28e154cdf8d3fe" ++
    "414527cb8e78f487d295a71fa06a8438ec816df146492f1747daf83ab81c0b929095041b7333c1e5fd2739b989ee464e" ++
    "4ecc63214790f7de321b2d8ed41ecad1f78a03b672a3dcf8e2a0bc42a92e460552cd6d4f24b95f0e0c3631c65e528d24" ++
    "e6d9893674a49abd3ccaa9ff04f0ca86a9141d104d5aa8bc4ee4a885fad9d5df07110ff6ba6ec962d3f1a7c42f9d014f" ++
    "480b5bdd60af857804729eba6480180ff21ebc03c0beb0a45dd784c6bb62a58bf4e8f36dafbd5b58fe8e73c18e98fa3b" ++
    "13b9e2dc00b01289fa96d5e66d84934eb7b732889568edd693bf7b3390c28c8e2454933956ef7c3dc681ba8f02b55a33" ++
    "ea65a4ec585ac0b6802170b53cb00d3bdae62b8501d2374f44079376dd1e6fd2eb5183b48fbdbf198d5f23a157399948" ++
    "deb4eec009ae3121045195076f2a906b5433567dcce45db55b913fe88caccad07b59f690bc46bd7e771ae6acf4944899" ++
    "20643e4dd1f7eee2791d4c56c3e1247162b2b7cfdbd6a3e737f3119e0b0356f9e8e0fac4421acfb2b5e0209d78a7634e" ++
    "7d64fdfaed728b4ec2177bef848d3b46d07dbd1502e94b6a7c5bab0b35989df1723eea30fd307762dacd8b9616c36371" ++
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
    "ffffffff9ffb7bab5e31d08db816109a95425fbce9e1e95786783899c274350c40393d37cfa483824e0fb8fe8ac30214" ++
    "191ed41eff5653a8328e4d857be9170fedbf393ecbb0ea528eef5ee0e33f1b612172bb460ea3124fc4ab8f014db5ddc3" ++
    "1177a3afdb751c4fe2bcb8b224d192bce805e983c3d3e33ca84d13a5e933979d80acf5a8a153b2f5d4e482fa205da1e5" ++
    "fa4ca14b033e279682737d0efe76792027511cfbb7d328aabf34aedb1002b306eb2d856d5443b31da3c7cda14e68f311" ++
    "da0da7bda2abb16ae739e8f239a6111b6c5777099cf8353452a66dfe0633ed16cab1d6f5a9e64244c2e7f0d54f749dae" ++
    "219f4cb9b0e386513900bc6cc3d4897cc6ef69139412d2c54626d462017610fedef42cb56729c1c4e4acf216077b26c2" ++
    "da16c9817574ad41ee421d61782784fec77cd2c7fd00763ab955a3e2670d79a579557042a76925e3d938e44ec5cff513" ++
    "663f9906908b14081a2ad7af1ae71ac390f89a5f1b2ad15e727ac983d77826b36ec71d2bc478c0af20a10034f0835d03" ++
    "82545152a8344302d41095ea1d6bc9cc3669151467f57975a2e268bf05dc9d20ce9ef96b25c970844012d7ff12d2355e" ++
    "5da305b4aa94ed852655c6c654064e19409a14a701850343ce2e3e6e17f37b97a1e6e202bad425b38dc73789df77f06c" ++
    "9fa3cccf870b8cfb5f482a81415b8e9fcbec2523819b7a7d538e77a9a0483257c05730cb16ac645eb502914e45940291" ++
    "b813c7fdea86700babcc5440305d584319d110762ec6f3639abfd679e9b661718a2fd15f188ee54e8ee632fbf020d100" ++
    "8d91713757744918b6707b9bb58fe279959639179541bf63133afa21792c6884c922243cbf82d73edcef2cc893330f82" ++
    "72926930f519e3632fb4c4b7f577929285095094848a2e1d6699203632083632724be2fb075b2e383bf0e61e9eba24e3" ++
    "e794432fcef740b7b1fc5f2978e2f408aceb6937be24093c709b440422ed3d43b50755c0d5cd9c6f18a1e91b1b01087f" ++
    "3d4e4aa18bc73ce92419f519c0f18bed231fe791b4ab3eaba6299dc7968150678cbbc8a903df148fac9ab73b9e96c766" ++
    "855b7b5b96d21e4149bf0375f17e75a6037260166a9f371daa46c9a4646f31768e51aa078dcaa9e3b5b7cd77ff61844f" ++
    "571cf94a560a98c6e01448a2dd59cc31a24ab5ac85bc18406c614590fee0c59d1c4ab302cc8852c909806b338186ea92" ++
    "6de86d71c0f8c8bd76bfdbdd7165c8e4169faf965e05d7a739797bb044fe798c08cbd2c6038ab4256cec58ca877d90b3" ++
    "4485f422db57121d4a842210c03be9c119a06e501785524f982abcbe4aea7a888ff65c9469da9f9352a4cc6d2a84ef32" ++
    "6a5cc48f1cda1cbf934911b4b751ba88d3c909241f7265a1c075f9e52e7ed5333e34e2511ac6f15e3f307dc1ed66f3f8" ++
    "cebc681d85d51f8d48012f06d60fffed232b6e70e3ad8ea3d5b2901ca4f01710d89d62e520a634611f00d1a8c4426f1f" ++
    "c27e958f2b3595dbe68e1ed775c602b33d685ac35ccbd4ea94a0b645f7822987cdf5b037e02cca3cd8dd8fd4ff7f6e7e" ++
    "447e7dfde8c55e6f702eabfd96b4bda1fdcd7a64255eb493c11d5da9d7497f4308461c6b73f36d423cfe71f2931177f6" ++
    "d6d8c3cb4b67f52031741ee65e39bb46fdd2e4be2d1b49cd769166e3db94be6d1a9a871d438707b70f730835b3c599cf" ++
    "7df2944995f943eede008b807ed250f788975b153251cc687169f196bd2e4d8be1434def535e13f704f152b600c5b623" ++
    "270a6ca19320f4933273b92197237fad717825c694cfe2a7dd86f5606120413d50ceef9966d3a6e2ae4be6eb375f6dd4" ++
    "cec542a7261d9975f200a8c3287229329196ebc1045448a666b92e23e8211bbb0e280cf9bb393677e52ed6531323a64a" ++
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
and the chains opened at those digits. -/
def sum146Signature : Bytes := hex (
    "ffffffffcee801000000000000000000000000000000e95786783899c274350c40393d37cfa48382baa68662f4937011" ++
    "da906c8892bc2f81c6f0cafb9842ad91a9759025481ee0e4948001f5312bef1d9df506fce9b05f0392b2b7efd97c6ca4" ++
    "830e3781a714dcb08a97105fb7009ef0b4febf50a46edd6f404c0b9a9466246dae81628686780b5363d8f69cbcbb5557" ++
    "6ff4efdfb67c00a431e74733992958b1cfb463f34f5328aabf34aedb1002b306eb2d856d5443b31da3c7cda14e68f311" ++
    "da0da7bda2abb16ae739875b0f7a3a288dd18ef36b56f8749b59d107b7de620f62bbc31543ba197b71f0da9a793a9dae" ++
    "219f4cb9b0e386513900bc6cc3d4897c253d0791603016b0548653876ae2fd0f6cd92cb56729c1c4e4acf216077b26c2" ++
    "da16c9817574ad41ee421d61782784fec77cd2c7fd005c277d2d0b659ef655e663b3d2df739f9a13fbc321f0eda45954" ++
    "068f2f6b7554568f814a968f828b02e5638213f8fe236f4dc0bf1146d77826b36ec71d2bc478c0af20a10034f083ba3f" ++
    "16c2cb5b63675a282378b20c093faa6d337a706f5b221c42b5297aff4c880cb783bdfd3f7d71e2843daabf332572afe8" ++
    "8a9b2866aa94ed852655c6c654064e19409a14a701850343ce2e3e6e17f37b97a1e6e202bad425b38dc73789df77f06c" ++
    "9fa3cccf870b8cfb5f483fe7fc579509f14691511e75108afad5ddcc05d45a4dd07c713b545f81965978a09e00510291" ++
    "b813c7fdea86700babcc5440305d584319d110762ec6f3639abfd679e9b661718a2fd15f188ee54e8ee632fbf020d100" ++
    "8d917137d1dd8a6adf61e194ddf16e7087d072e45f681735806f35a2ddf0b21aa9a57537605d0092dff9ca3318b92da1" ++
    "702a18d0c2378a9262504f3ef02c179f70dcd07c785ff1ab3283f74448315643b886fe902359a37033c84a627e4e24e3" ++
    "e794432fcef740b7b1fc5f2978e2f4085f4c56332e2273c5988f0465406ebaee991ca2e140b34f22ff38839ea4648d54" ++
    "6faf0e548bc73ce92419f519c0f18bed231fe791b4abd4dd76560ee85fb6d82e7d63dfa231974ee90f9ede0e38bf727a" ++
    "fa5e986c114efca2a06a0ff8b5be36e144e81ffab7969c93546cfc1fb2e94f996304d45e95da2dffcfa544e0dcd902c2" ++
    "40b118988f19f93a23001522cb6fc5a64fe5afec02ba9972b4b45f74eaed60f91446ae890eb734738aa5945a2387a2a1" ++
    "1464cb94c0f8c8bd76bfdbdd7165c8e4169faf965e05ef77676a9e4f5065f7a8550217f8432bae116a6648b94378e357" ++
    "ce6530bdeb45f750cd751b7cf09427cf58d3f70d513b66bd017149bb2cef9d58f15dacd245dc21f9a9756fa4ac81a004" ++
    "d55096b39f0feba99c5e5ddbfc876302a85f619276d3c609a5c233568c5c2c3943802e9fb3da7dfcfc82563cc43ad480" ++
    "35c1af813881e1603303c91a04c30c0b0239b4daaf608ea3d5b2901ca4f01710d89d62e520a6346115de331e99dc3fe6" ++
    "b1c874af87e37f8799916aea1e5ad76392e26fdf830c4e46e0f37948042d52a98572d893bbd12378e0ad50e8cc321cf5" ++
    "709fdafe495e64e78f9ec101725a67f6fdcd7a64255eb493c11d5da9d7497f430846d67b1c3b799a4616f2d06e44b2d6" ++
    "5d55f9b24b67f52031741ee65e39bb46fdd2e4be2d1bb15bfeb4dfec1dd669a415cebb9b2d39233b866f8c6ff7b3b19b" ++
    "def7d4f1fdec9999f706f1389f074acb6f978daef6b0ef138f1123a8bd2e4d8be1434def535e13f704f152b600c5b623" ++
    "270a6ca19320f4933273b92197237fad6e2355ead5825cf12af381cdfa3eabc535c5ef9966d3a6e2ae4be6eb375f6dd4" ++
    "cec542a75d66858d84db5331e40d74ae00d2d1fa7a7648a666b92e23e8211bbb0e280cf9bb393677e52ed6531323a64a" ++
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
    "fffffffff8d501000000000000000000000000000000e95786783899c274350c40393d37cfa48382baa68662f4937011" ++
    "da906c8892bc2f81c6f005852f382ef7f944329fbf1118b346c33800954b2edf868f7c2c5450721251a66631cb9de17e" ++
    "63d56caaad770d0952145ca7085fe4e3797315cb6cdd3d2f3e80cb64d0cafc22f07f628686780b5363d8f69cbcbb5557" ++
    "6ff4efdf5b07ddfdf3108f31c62b39d203a3f3c5a12a0ab01f113a01b8225c579fb22fb8fe93724057a8500ce0e3ff35" ++
    "29ebeb4ec9cb87c7cfb579c49e46ceeabee7f9001933c65f74b7dbf7b9e32213fb56569c9d4316e735bf7d5f74d7311d" ++
    "5863f3063555f5dd294b3bfc59e7a208c6ef69139412d2c54626d462017610fedef42cb56729c1c4e4acf216077b26c2" ++
    "da16c981405422a9f31ad6444a552f056b1897fbad50b59218603ebd3be8accde2c559f49c817df065155ac23fda3888" ++
    "af788e9cedad9ed7e1346bc4beb757c0d419a25334d52d911b6ca93d861894f6448153468da0106b8819786db7ccba3f" ++
    "16c2cb5b63675a282378b20c093faa6df81ab40b5afc206d2d6bfb9a4836808110c2f96b25c970844012d7ff12d2355e" ++
    "5da305b4424c7b092f686f028ecb3aacec8e01b3984c0343ce2e3e6e17f37b97a1e6e202bad425b3831e6406c727cb56" ++
    "220bb6732125cc9d40142a81415b8e9fcbec2523819b7a7d538e77a9a0483257c05730cb16ac645eb502914e45943dec" ++
    "dc0456fcfc8807242d1505f3caac2e00ef5cd8cbb5a1c50e7571ed8bc25868c732c5d15f188ee54e8ee632fbf020d100" ++
    "8d91713757744918b6707b9bb58fe279959639179541310fa747c84c00e2c618f3e9aebd905139dcdff9ca3318b92da1" ++
    "702a18d0c2378a9262504f3ef02c179f70dcd07c785ff1ab3283f74432083632724be2fb075b2e383bf0e61e9eba7549" ++
    "b2df14bd4ac06c4669d1766b4b8d6dad59c1240e5f5263765d6b10721beff018bbda55c0d5cd9c6f18a1e91b1b01087f" ++
    "3d4e4aa1eaf83f37adb77ac18349fd0e7ce9bc199aa4d4dd76560ee85fb6d82e7d63dfa231974ee9ac9ab73b9e96c766" ++
    "855b7b5b96d21e4149bf0375f17e75a6037260166a9f371daa46c9a4b2e94f996304d45e95da2dffcfa544e0dcd95807" ++
    "5f5c88f82e6495d0753629f619d4a2422c332706eee5517855218867c2b9db8bb6a8ae890eb734738aa5945a2387a2a1" ++
    "1464cb941beb9ed1b4adf6feea1982394cfb68e79937ba9982c875c5ee9ad9dbc15fcf1a1028306b6a6648b94378e357" ++
    "ce6530bdeb45f750cd751b7cf09427cf58d3f70d513b66bd017149bb2cef9d58f15dacd245dc21f9a9756fa4ac81a004" ++
    "d55096b39f0feba99c5e5ddbfc876302f9592949527128842ea6455ab83428e44f412e9fb3da7dfcfc82563cc43ad480" ++
    "35c1af8185d51f8d48012f06d60fffed232b6e70e3ad3977248b4c1069771d8e6d320c1f20d5f17e427cb07e33e3e6a4" ++
    "07291996919112e9c0aa6aea1e5ad76392e26fdf830c4e46e0f37948f7822987cdf5b037e02cca3cd8dd8fd4ff7ff64f" ++
    "7208a690a413a42520ee1b7c89b6a6d0fdcd7a64255eb493c11d5da9d7497f4308461c6b73f36d423cfe71f2931177f6" ++
    "d6d8c3cb4b67f52031741ee65e39bb46fdd2e4be2d1b5058cf63d7dfb67a3d266b15510398269969423e1cdf7fb67fe4" ++
    "7092c6b1e1984d418d628b807ed250f788975b153251cc687169f1960ca228f849e6796b3e83b98526108fe020ce7af6" ++
    "3411af959f413c00d5dce70c1c6ce1bd066ad25116391c7cf73dce45ffec9b3e28e74ce3d5adb0cb5c8559a7cf32b14d" ++
    "5d1d3ff0ab8031fe14f847c193cac7946881b6a33ace48a666b92e23e8211bbb0e280cf9bb393677e52ed6531323a64a" ++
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
def R0 : Bytes := hex "e62bdba6a2ec1b28b29158630180fb97ef17"

#guard run (th lowP (adrs RANDOMIZER 0 677) (S ++ message)) = R0

-- The search of `sign`: 361 attempts, the randomizer `R0 + 360`.
#guard ofLe ((lowSignature.drop 4).take N) = ofLe R0 + 360

#guard run (search lowP 677 message (ofLe R0) 360 0) = none

#guard (run (search lowP 677 message (ofLe R0) ATTEMPTS 0)).map (·.1) = some ((lowSignature.drop 4).take N)

-- `sign` reproduces `xmss.py`'s signature: the one evaluation that rebuilds `2^10` one-time keys.
#guard run (sign lowSecretKey 677 message) = some lowSignature

end Tests.Spec
