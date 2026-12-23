import Epoch.Spec.TransactionWithoutSpendAuthority

/-!
# Transaction statement test vectors

The transaction's relation without spend authority, and how its public input and witness are
written, against an independent implementation of the statement's primitives in Rust, on two
statements: one of 2 Actions and one of 4. The keys, the sighash and the notes' parts are BLAKE3
hashes of ASCII labels: `NAME ak`, `NAME nk` and `NAME sighash` for the vector `NAME`, and for
Action `i`, `NAME X i` with `X` one of `d` (the first 11 bytes), `rho`, `rcm old`, `apk new` and
`rcm new`. The siblings of the first spend of `twoActions` are the empty nodes, and those of a
dummy spend are arbitrary. So any implementation can recompute the rest from what is here: the
anchor, nullifiers, new commitments and public input string were computed from them by the Rust
implementation. It wrote the flags in 4 bytes; the 4 zero bytes that make them 8, as the
specification now has them, were added to its strings by hand.

- `twoActions`: a spend of the largest value at a position whose bits put the node on both sides
  of the tree, and a dummy spend, of value zero, whose path is not in the tree; outputs of the
  largest value and of 1000, so the value balance is negative. Spends and outputs are enabled.
- `fourActions`: spends at positions 1, 2 and the last of one tree, so every other node on their
  paths is an empty node, and a dummy spend; outputs disabled, every output of value zero, so
  the value balance is positive.

Each vector satisfies the relation, and its public input is written as its string. A change to
one value that one rule reads breaks the relation; a change of `sighash` does not. Tests run by
compiled evaluation, not proofs.
-/

namespace TransactionWithoutSpendAuthority.TransactionVectors

open Blake3 Transaction

/-- The bytes of a hexadecimal string, two digits each. -/
def hexBytes (s : String) : List Byte :=
  let digit (c : Char) : Nat :=
    if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec go : List Char → List Byte
    | high :: low :: rest => BitVec.ofNat 8 (16 * digit high + digit low) :: go rest
    | _ => []
  go s.toList

/-- 32 bytes, from 64 hexadecimal digits. -/
def hexDigest (s : String) : Digest := Vector.ofFn fun i => (hexBytes s).getD i.val 0

/-- 11 bytes, from 22 hexadecimal digits. -/
def diversifier (s : String) : Vector Byte 11 := Vector.ofFn fun i => (hexBytes s).getD i.val 0

/-- The witness of vector `twoActions`. -/
def twoActionsWitness : Witness 2 where
  ak := hexDigest "6dad782b5dd19cc39898bff2a944fd5e7d2ad9e3ff62a6f6390cc81279716a4d"
  nk := hexDigest "1c889bc5d54afdb0856f269379527b5661b306ff3300ecbed367dcdc6cc06988"
  actions := #v[
    { diversifier := diversifier "13c1eb94906be1b56fdd80"
      valueOld := 0xffffffffffffffff
      rhoOld := hexDigest "cf2145bace56e424ae5844a8faeaf2fa2bd6e13ab9b04cbe9e1d580153613a55"
      rcmOld := hexDigest "c171a7ce2ffa1b5bdcbbb90b51a9de643e501a46623ecb679956c2d97d490220"
      position := 0xbadcafe
      siblings := #v[
        hexDigest "0000000000000000000000000000000000000000000000000000000000000000",
        hexDigest "20e23b462ef3442d8c4858d67de8d5bfb8fc9467c682a9fb5669872e379227e0",
        hexDigest "5af2875492530bb83620b454d4b9094a26d96c228bcf44fef1a5018cb49fc4a8",
        hexDigest "4b4628c5f810522ac545fd6b361cc7d5a5e1125ea04135aba8a123235f5b4997",
        hexDigest "caa270b864a8b1384164ca8f5e116c1a032619a10e195e2e239b67e93b708552",
        hexDigest "9c7993c36c80224feb8c3beb7a2879a1b2614072e6b66bc99ebf953462969171",
        hexDigest "e1a4867e6cf10a12dd08369622cbc9abe78e8001f577df684f20c00a2e936259",
        hexDigest "ec5e707a1ad33abfba03bb3aa872b933c9968ef7531ae8a6b62f76e250548dc0",
        hexDigest "ce07c391fbd6b1d101a581c92d6dadc3a0cbe1fcda50c6dbd5f1fcdca42c9994",
        hexDigest "e0661a92ba7141d64ea34f173cccc90b0d438c2305af3eb9288c00485c6b8c56",
        hexDigest "0f39c45f785dd598e2aa99e0d4167f1bfd7ec1d9bd22b317ddece23df0b2f177",
        hexDigest "d63c87ac3c263da7cbb7676593893443f63532dbcb47dd9e58ffd98ddb17ae37",
        hexDigest "05e5daa2fe87387889042fdd71fa6c0e2cb3be7fa28e59a421bb951aac82ba57",
        hexDigest "c942ebeba7aa59a1cbbda645590bdbfa21d33ceb15ed475d605c41ce4b6bce1d",
        hexDigest "b85124e001840ecacfd88482357c53cf557fafa27ae3ba7ad92b36ac2e5e53f9",
        hexDigest "1091e2f7d41c231e717d9df992ba945d8e11ee90a0383067b85b9adb3958807d",
        hexDigest "64ad2f8cc11dc5e3d0276800805d14d037219e256c9b04fd83d9c930762a07c5",
        hexDigest "eaad187b01ae9118656d311d445cde41df5a8804f5f1b4096d4bf054ba56e648",
        hexDigest "6b8c9c3e991f41356a188f85b934751b9e73956d61cf498b7165189b3908981d",
        hexDigest "d66e1ba72d8f96d7d4784dad1b2c8fe25fa6eb8493bdfadefc00f5e7adb4d285",
        hexDigest "d582cdfc867590a7e4e8596566b179116831756b426169554e806b5f0637a246",
        hexDigest "39ec9ff9e303ffff891361d7522f17f4387287891ce9b6617f4baf56a4fd67e3",
        hexDigest "ad19516e1f2acda9ad5d27731d863b02c090ba33378863d23bf8e7f0b29847c9",
        hexDigest "a851be49a7282f534981ad3accd74e81c13c1d1a3b923384194a224e14394321",
        hexDigest "a3e52b1442ed559bd6072cbac521f1fd3c341facbe4652ea89fbe108db6526c0",
        hexDigest "abd6de7c1d58aa98ffdbd3d134dd4d96cbd837cff255dfcbbf387791e86676d4",
        hexDigest "2ffdec4014c9c1eddb1901dd903be9f1f4cdd7bbcf13f5f5d34162c87107ca60",
        hexDigest "1d9fef9c0ec0bbb718946e1ba2b8e54d9532c066cfb130350ccbe82b8303ca07",
        hexDigest "a72eb61b2051a3abc7677a7b8e9f172a1319eaf6e8e7b0f990c21857033e5c99",
        hexDigest "99c544e1230bca8e8d52f20e584da1d5877b7a6583870573f3fd92c528c0064f",
        hexDigest "a93b4e236284e82eb289e46e25fc0ba8be2d693f9eee991eca84bc16c20f286e",
        hexDigest "6aa7f2abfc489c5b727ff4539c8c02b88550490faf82240fbf8c9e41668d5f4e"]
      apkNew := hexDigest "2a954674988d99f977ca37d9cc553c6222b23305f4f17a3aa75acf25e966efd4"
      valueNew := 0xffffffffffffffff
      rcmNew := hexDigest "82799ac5dabdcec123b0072fb76798dd90cef320edf79b1968d4817d9109e53f" },
    { diversifier := diversifier "d42516d1465f5459b8c494"
      valueOld := 0x0
      rhoOld := hexDigest "383d44ed31c48ebe055079bb8f258b0ac51b6dec0c61c784a407b78a82011c0b"
      rcmOld := hexDigest "b8e72754994a6d80c1bc2cd99c12384dea917a8b4c1ad630e156580d2296b59e"
      position := 0xfa
      siblings := #v[
        hexDigest "2f07f701af21febe6562249f916804061ae778569a6ff468bd4f78ed4e9a5011",
        hexDigest "bd63583d669a044a08415d4b00c37ff9208710db110791a3e0bb85910b06b856",
        hexDigest "9716fee25fe4816e5339b6228995de974682a96e7a6caf0cc2307336132fc671",
        hexDigest "1dff8f210b2436ec4f0ff5f87bb0ae358dea4b10f588b5b8f93bd7f75b77c0dc",
        hexDigest "1720aa43a24c7cba7f81af28f8a1d64892e0dc70ff907a4deb38294027830c0d",
        hexDigest "b9c3d314f154e1902796ab3ee77d1c287c668a782319fd274363b0b091632fe5",
        hexDigest "4be38ffa8ac20dd5b577a32596c668e46a09809966df79811a009632b7fdc849",
        hexDigest "29787f20ac6630ea5ba48f7d835234f44d6230fb789a29026c0fed0c1206c2e9",
        hexDigest "3a22a338c33ca668e2c8dec38f74d3a34029f87798000a68e4c6cdfb4913e637",
        hexDigest "0f7f87b815a5c5c393c037b6bbc21afc124b56ec1e3791fd978c7246139466ae",
        hexDigest "513b42c872a13a3c38ed3ee5e4593324b0cc820b6f4c94c0f4ebc293931b098b",
        hexDigest "ea454be01e71a0820271e67c1275271ca50d2bbe167cb45ae8437dd1bef6382b",
        hexDigest "bc01a6ebc231cb9c57dfce83c2c6f6a6c0dd64e87c0434697d15b56a40e5d7c2",
        hexDigest "09ad4e004400178104436dfc3408c5cb1f7e06cd2bd8cecbd57d555a0bb2348f",
        hexDigest "7c44daa376335f8e3b0222040ecd3931b7d65959ee8754c3fb0bb8091dc3c587",
        hexDigest "b7ef46724f1628f96a933ab77393a0f44360c3cfe598b6fe1b2e083dc0813f5d",
        hexDigest "6e0b02c53ae6b4315b687295c9afb57df17b065a8064509e3d3c61109671229d",
        hexDigest "cb62eb0fb26a6d550e3ac6a5762e0fd9127b0d32225a86185290fec2d6f66579",
        hexDigest "bf83a2640cbb1939687c4a70a9c32d4d5a7c9cd50a8ec95552d7b5b72d0e8baa",
        hexDigest "c2cbe75a2a213d422747909e89c8e140e3b19c122a9634234645d33201ebe904",
        hexDigest "e4aa744818802ff3a0d40347831586ff39bf7614f42bbb90215e8823ff03d725",
        hexDigest "1272fdb87df38d51d8a99a5f0362f1fd3362957be3e39c959bb5f92ef39cf285",
        hexDigest "a868a13335f81094548922e44af6c59421a1afed9656d9be58b405836a960ed3",
        hexDigest "81673941dd5a007deaeb31b6d80dcc2d167efcf2c1848bc9d7875bb425b28a61",
        hexDigest "b1b2c64018634d475834b5a979482b5becf01f79c65c4e7eed88f5a9ce3e0905",
        hexDigest "ad0f2583597469c47cfa18e89210680b425aa7ffbfd4dbf904b3e9f8e8c89502",
        hexDigest "265f00089584b049f3e85a91d028b75baf501c9460a11db5dadf7ab32bba8e42",
        hexDigest "734d57baa85f536ccd84f886c9053cda3e029cdaf156314609c261c682233a17",
        hexDigest "c1a26b0ed3eccac0b690f2201c5a8c2f53d88ba0c272c4081f7d6bb45a38a264",
        hexDigest "36e8b3dc9da285a04c844c945a290cdc84dd7ab4cc8763b0cf207583f880eb8c",
        hexDigest "58ff5b0958c7b79cbc464b92012889b68193bce50a9cd9e30b04c854058ef048",
        hexDigest "5e387259b82a1a9059b1718a9ad7199edcc6b7db9d8f8884c3d00d957e29dbd9"]
      apkNew := hexDigest "dd445489692e8d1f7ca1d7f9dae1cdcd3c140522ab6ae30d116855e3eb460403"
      valueNew := 0x3e8
      rcmNew := hexDigest "cc5455a6ff2266503662de04aa41310adc092fd12a26c31479435aedafa4a5de" }]

/-- The public input of vector `twoActions`. -/
def twoActionsPublic : Statement 2 where
  sighash := hexDigest "9a0500d833dd97f70c6067f422b8219ea05a91f36bb2ddf7897acda3f022b71b"
  anchor := hexDigest "f4106f91d5ad20f05f8f2b1ffc2b2f443ccf9bae76ed59a58a4087c7bc87f03e"
  valueBalance := 0xfffffffffffffc18
  enableSpends := true
  enableOutputs := true
  nullifiers := #v[
    hexDigest "8f5b00f01e159ac369a391e7e5be43eac63eac203e8e84da5281f02e0fed0e8e",
    hexDigest "a117cddc95bf65c4bbd36c920573a9cc11f1caad152b17944d66f7bf509a09a0"]
  newCommitments := #v[
    hexDigest "4f67d83239627850668010845795fccb06843eb083d5c2ff5c75981565b77f8d",
    hexDigest "99e1fdc1db210eb4465e2701104cb41113a5a5b0f6e7aa160bc51a913c330623"]

/-- The public input string of vector `twoActions`, 208 bytes. -/
def twoActionsBytes : List Byte := hexBytes (String.join [
  "9a0500d833dd97f70c6067f422b8219ea05a91f36bb2ddf7897acda3f022b71b",
  "f4106f91d5ad20f05f8f2b1ffc2b2f443ccf9bae76ed59a58a4087c7bc87f03e",
  "18fcffffffffffff03000000000000008f5b00f01e159ac369a391e7e5be43ea",
  "c63eac203e8e84da5281f02e0fed0e8e4f67d83239627850668010845795fccb",
  "06843eb083d5c2ff5c75981565b77f8da117cddc95bf65c4bbd36c920573a9cc",
  "11f1caad152b17944d66f7bf509a09a099e1fdc1db210eb4465e2701104cb411",
  "13a5a5b0f6e7aa160bc51a913c330623"])

/-- The witness of vector `fourActions`. -/
def fourActionsWitness : Witness 4 where
  ak := hexDigest "139860192b0cac56bfc29c3cd56dab6c3c6339e65b7296344881e09a42ade65b"
  nk := hexDigest "e532612669baf31dfe885ce57f8214f4841e4f3c64df55a199095712e673d7ff"
  actions := #v[
    { diversifier := diversifier "02ee07b47ec48b3bc42394"
      valueOld := 0x7
      rhoOld := hexDigest "bf2ab07725556df0f0a48c1896385d424de35a5ff184095871e803fb509d5674"
      rcmOld := hexDigest "ef776692f4fced1a8cb4549da14d719f18838785b553250c0197913e8929d963"
      position := 0x1
      siblings := #v[
        hexDigest "0000000000000000000000000000000000000000000000000000000000000000",
        hexDigest "875ec439705a362672b2b2aedee8d3637738e18a5625fb0442d8e03772607b96",
        hexDigest "5af2875492530bb83620b454d4b9094a26d96c228bcf44fef1a5018cb49fc4a8",
        hexDigest "4b4628c5f810522ac545fd6b361cc7d5a5e1125ea04135aba8a123235f5b4997",
        hexDigest "caa270b864a8b1384164ca8f5e116c1a032619a10e195e2e239b67e93b708552",
        hexDigest "9c7993c36c80224feb8c3beb7a2879a1b2614072e6b66bc99ebf953462969171",
        hexDigest "e1a4867e6cf10a12dd08369622cbc9abe78e8001f577df684f20c00a2e936259",
        hexDigest "ec5e707a1ad33abfba03bb3aa872b933c9968ef7531ae8a6b62f76e250548dc0",
        hexDigest "ce07c391fbd6b1d101a581c92d6dadc3a0cbe1fcda50c6dbd5f1fcdca42c9994",
        hexDigest "e0661a92ba7141d64ea34f173cccc90b0d438c2305af3eb9288c00485c6b8c56",
        hexDigest "0f39c45f785dd598e2aa99e0d4167f1bfd7ec1d9bd22b317ddece23df0b2f177",
        hexDigest "d63c87ac3c263da7cbb7676593893443f63532dbcb47dd9e58ffd98ddb17ae37",
        hexDigest "05e5daa2fe87387889042fdd71fa6c0e2cb3be7fa28e59a421bb951aac82ba57",
        hexDigest "c942ebeba7aa59a1cbbda645590bdbfa21d33ceb15ed475d605c41ce4b6bce1d",
        hexDigest "b85124e001840ecacfd88482357c53cf557fafa27ae3ba7ad92b36ac2e5e53f9",
        hexDigest "1091e2f7d41c231e717d9df992ba945d8e11ee90a0383067b85b9adb3958807d",
        hexDigest "64ad2f8cc11dc5e3d0276800805d14d037219e256c9b04fd83d9c930762a07c5",
        hexDigest "eaad187b01ae9118656d311d445cde41df5a8804f5f1b4096d4bf054ba56e648",
        hexDigest "6b8c9c3e991f41356a188f85b934751b9e73956d61cf498b7165189b3908981d",
        hexDigest "d66e1ba72d8f96d7d4784dad1b2c8fe25fa6eb8493bdfadefc00f5e7adb4d285",
        hexDigest "d582cdfc867590a7e4e8596566b179116831756b426169554e806b5f0637a246",
        hexDigest "39ec9ff9e303ffff891361d7522f17f4387287891ce9b6617f4baf56a4fd67e3",
        hexDigest "ad19516e1f2acda9ad5d27731d863b02c090ba33378863d23bf8e7f0b29847c9",
        hexDigest "a851be49a7282f534981ad3accd74e81c13c1d1a3b923384194a224e14394321",
        hexDigest "a3e52b1442ed559bd6072cbac521f1fd3c341facbe4652ea89fbe108db6526c0",
        hexDigest "abd6de7c1d58aa98ffdbd3d134dd4d96cbd837cff255dfcbbf387791e86676d4",
        hexDigest "2ffdec4014c9c1eddb1901dd903be9f1f4cdd7bbcf13f5f5d34162c87107ca60",
        hexDigest "1d9fef9c0ec0bbb718946e1ba2b8e54d9532c066cfb130350ccbe82b8303ca07",
        hexDigest "a72eb61b2051a3abc7677a7b8e9f172a1319eaf6e8e7b0f990c21857033e5c99",
        hexDigest "99c544e1230bca8e8d52f20e584da1d5877b7a6583870573f3fd92c528c0064f",
        hexDigest "a93b4e236284e82eb289e46e25fc0ba8be2d693f9eee991eca84bc16c20f286e",
        hexDigest "cbb5946ae51e6587bada065d626d6ab804300cb6b7d274bfcdf1f080506cc727"]
      apkNew := hexDigest "f38278a5757f7fb1109cbd3e5c871dae3c401230df88f3b4d12a81a6bd4dae89"
      valueNew := 0x0
      rcmNew := hexDigest "a0387d9921a41068bf752cc8fcd08a3e717ead365acaaf49beab54c14fa1bea4" },
    { diversifier := diversifier "bb07ba1139a9fc1b6f108a"
      valueOld := 0x4000000000000000
      rhoOld := hexDigest "2609a527a651d6701bd7914cb9147c92feef30554cc7d619d681875f70787f23"
      rcmOld := hexDigest "b1d1cf619bf3da8ab0d1b751be586738c291bd001dd4912205054d2f7d951e29"
      position := 0x2
      siblings := #v[
        hexDigest "0000000000000000000000000000000000000000000000000000000000000000",
        hexDigest "64a6f0b33cfe96cc40ef1a76d2a84b7bff8e5014e4578e6fa52e58f30533bdf3",
        hexDigest "5af2875492530bb83620b454d4b9094a26d96c228bcf44fef1a5018cb49fc4a8",
        hexDigest "4b4628c5f810522ac545fd6b361cc7d5a5e1125ea04135aba8a123235f5b4997",
        hexDigest "caa270b864a8b1384164ca8f5e116c1a032619a10e195e2e239b67e93b708552",
        hexDigest "9c7993c36c80224feb8c3beb7a2879a1b2614072e6b66bc99ebf953462969171",
        hexDigest "e1a4867e6cf10a12dd08369622cbc9abe78e8001f577df684f20c00a2e936259",
        hexDigest "ec5e707a1ad33abfba03bb3aa872b933c9968ef7531ae8a6b62f76e250548dc0",
        hexDigest "ce07c391fbd6b1d101a581c92d6dadc3a0cbe1fcda50c6dbd5f1fcdca42c9994",
        hexDigest "e0661a92ba7141d64ea34f173cccc90b0d438c2305af3eb9288c00485c6b8c56",
        hexDigest "0f39c45f785dd598e2aa99e0d4167f1bfd7ec1d9bd22b317ddece23df0b2f177",
        hexDigest "d63c87ac3c263da7cbb7676593893443f63532dbcb47dd9e58ffd98ddb17ae37",
        hexDigest "05e5daa2fe87387889042fdd71fa6c0e2cb3be7fa28e59a421bb951aac82ba57",
        hexDigest "c942ebeba7aa59a1cbbda645590bdbfa21d33ceb15ed475d605c41ce4b6bce1d",
        hexDigest "b85124e001840ecacfd88482357c53cf557fafa27ae3ba7ad92b36ac2e5e53f9",
        hexDigest "1091e2f7d41c231e717d9df992ba945d8e11ee90a0383067b85b9adb3958807d",
        hexDigest "64ad2f8cc11dc5e3d0276800805d14d037219e256c9b04fd83d9c930762a07c5",
        hexDigest "eaad187b01ae9118656d311d445cde41df5a8804f5f1b4096d4bf054ba56e648",
        hexDigest "6b8c9c3e991f41356a188f85b934751b9e73956d61cf498b7165189b3908981d",
        hexDigest "d66e1ba72d8f96d7d4784dad1b2c8fe25fa6eb8493bdfadefc00f5e7adb4d285",
        hexDigest "d582cdfc867590a7e4e8596566b179116831756b426169554e806b5f0637a246",
        hexDigest "39ec9ff9e303ffff891361d7522f17f4387287891ce9b6617f4baf56a4fd67e3",
        hexDigest "ad19516e1f2acda9ad5d27731d863b02c090ba33378863d23bf8e7f0b29847c9",
        hexDigest "a851be49a7282f534981ad3accd74e81c13c1d1a3b923384194a224e14394321",
        hexDigest "a3e52b1442ed559bd6072cbac521f1fd3c341facbe4652ea89fbe108db6526c0",
        hexDigest "abd6de7c1d58aa98ffdbd3d134dd4d96cbd837cff255dfcbbf387791e86676d4",
        hexDigest "2ffdec4014c9c1eddb1901dd903be9f1f4cdd7bbcf13f5f5d34162c87107ca60",
        hexDigest "1d9fef9c0ec0bbb718946e1ba2b8e54d9532c066cfb130350ccbe82b8303ca07",
        hexDigest "a72eb61b2051a3abc7677a7b8e9f172a1319eaf6e8e7b0f990c21857033e5c99",
        hexDigest "99c544e1230bca8e8d52f20e584da1d5877b7a6583870573f3fd92c528c0064f",
        hexDigest "a93b4e236284e82eb289e46e25fc0ba8be2d693f9eee991eca84bc16c20f286e",
        hexDigest "cbb5946ae51e6587bada065d626d6ab804300cb6b7d274bfcdf1f080506cc727"]
      apkNew := hexDigest "d502e5f8145b85d0b6df85f6e40337fe2109f1337ba99f802c0ca1ade2f2f956"
      valueNew := 0x0
      rcmNew := hexDigest "d015aa21e3398c402de17b2cbcbc4cf4d400d55791c65526f9f64c417c9d3c38" },
    { diversifier := diversifier "022d1285266a5c7838bff2"
      valueOld := 0x0
      rhoOld := hexDigest "c61b55713eca6a7b99b47c7c085f5d16b3df35ca0c3d7c20203a06c0329709f1"
      rcmOld := hexDigest "f9fd2b3aeb822ca1a57e122ee0b42d9ad25a0954bb100fa4a5977ec9700bc823"
      position := 0x5
      siblings := #v[
        hexDigest "e4aaceb7c96a27cafa4a2a60914a0de28e5ba8c3a02e4408624427f028a44720",
        hexDigest "939baa1e9eef2363ab5fdad3e3b7d9a3408d796ce6ed84acdfee8cdf60cf900f",
        hexDigest "1a05b97168149088d3b68261e9c658c0d7c2bd06f2e72fd66747b46b5805c592",
        hexDigest "ab1187704e4cb116d489ff2ba42e5d889d631edc2389cb8639cc42190b6eb5fa",
        hexDigest "d434e7b997ee292ede999dc8ff810fcf7d742c1e1e2da4cb826f88308f54a757",
        hexDigest "6cf94f79bb681ebc5a9fb1378903daff0b66cb21588d646f2e44924667a28e40",
        hexDigest "0c604ee3eb62fc8e935c60f3b0ca6407118c4e8ab96d779f2b7d88dd13fb2e23",
        hexDigest "02a0c2e440b300dbc0f64e06c21c625fce11bab220f4237ed271f2c51285c4e6",
        hexDigest "06cd234bab4ac084536ecb4dda662756e43fd9ef6f373c14f43c5c3dc2c8ccce",
        hexDigest "e81c0f3cd5c9ea0c9e31d9c04b6330f1a290b69b886297d295d9e3aec1429164",
        hexDigest "f69014a9ac8e0f98f164eb88092280f9955112fc45aef80693d1cfb11ce0ec72",
        hexDigest "9affc8ca53cdd41aa8b131606f5816f690f9055b3cc544272dc3f1d7e0cb391e",
        hexDigest "a918044a3450b56be70bd5b2be34e2f9f635a29af21d4cec860f944dbc0726c8",
        hexDigest "2a52f23f89baac1c636a9cccb14ce89de9d96464fd5f62b2af2290b8e9026569",
        hexDigest "6dd852c69903483605ce480b302463bd99bb9cfad20f0b93293567e19f07fcf1",
        hexDigest "da6b1f84c73b6fe56317685ce69bda42941f6908c80f9c0ccf246978abb9c696",
        hexDigest "7383590b66d32dc75843405fc28deeceb22341b78fd7d246d6917d8782d56633",
        hexDigest "0278b679b9d83caaec4f76afeec664f1a513ecec310d524a3be7ed6106129bba",
        hexDigest "1653f35cca4483bf337fb47d369373eb4d081b3349b5b06de22eee1f5349da9b",
        hexDigest "271c740d181f92d4f5d2dd0ec114bd5dac80bd99d5bb0e29ea5d79bbfb736c2f",
        hexDigest "a6ff6e8512200c7eaa6046e49ea7890671226052951cfb25f4d8b50b4ed28781",
        hexDigest "7eea7cddac4ee72a125d3d80002d2083379a0e04cb5a9e280bbdf365d377c1c8",
        hexDigest "b729f58b62ebda681b641d19f04436bedd437778d7dc684948890a15214d62b6",
        hexDigest "1fc7f8ccff8532a6fe481892d7c5c77143cbaa277aceb1985ee06e85b61bb431",
        hexDigest "5ecd2c9f1d0a10f7b1d32dfa3c0217f57d82e58b674641877cce6c625bffe3fc",
        hexDigest "4e0e080fe5a91aaa93fe797c2d6cf9c9d58f8ac1c97fb0f8793b277ea6ef0230",
        hexDigest "f499424eec268ec864a0cdde09d8323923349e06d3cb0e097b4509e7cec52a46",
        hexDigest "f3bf2a47af3ac3bfb6e176ac6c148e7c7b980cf27984e99f9a4a2525d4b06199",
        hexDigest "394ba8c9b73eb7da9502c2ed0648d712eef0a563c16a13614d91ce07af5824a0",
        hexDigest "90b4d2460ec2f1a702b3e6902259420a4a28d26b0cac711d0cd52399c1a1e15f",
        hexDigest "2164d8cfb0418a6518ea723e24db1e9ef4ed7f73b5c199d87401babbcd420c39",
        hexDigest "d89918583ee7cc1ff8fe01c8da4c5e8be083a3bbe9857a63345cc15f9c703085"]
      apkNew := hexDigest "06c4488de160235be719d3728475e47f5fe69222682dd55a0c7d554a400b8310"
      valueNew := 0x0
      rcmNew := hexDigest "3c791b6689e9d4f1a9285e3bce833b41bb47f3a1afe91b6a7cd26cba19981943" },
    { diversifier := diversifier "584af35fb55a67586de3e3"
      valueOld := 0x3039
      rhoOld := hexDigest "b650d5c085392a3feba41f00e81e76b134718f369db2a9230e36f8e887a5dd8c"
      rcmOld := hexDigest "6d97f410516cf0672a17ba2f0cff70fe06c00fa3235f8b207b0f709f3aa4231e"
      position := 0xffffffff
      siblings := #v[
        hexDigest "0000000000000000000000000000000000000000000000000000000000000000",
        hexDigest "20e23b462ef3442d8c4858d67de8d5bfb8fc9467c682a9fb5669872e379227e0",
        hexDigest "5af2875492530bb83620b454d4b9094a26d96c228bcf44fef1a5018cb49fc4a8",
        hexDigest "4b4628c5f810522ac545fd6b361cc7d5a5e1125ea04135aba8a123235f5b4997",
        hexDigest "caa270b864a8b1384164ca8f5e116c1a032619a10e195e2e239b67e93b708552",
        hexDigest "9c7993c36c80224feb8c3beb7a2879a1b2614072e6b66bc99ebf953462969171",
        hexDigest "e1a4867e6cf10a12dd08369622cbc9abe78e8001f577df684f20c00a2e936259",
        hexDigest "ec5e707a1ad33abfba03bb3aa872b933c9968ef7531ae8a6b62f76e250548dc0",
        hexDigest "ce07c391fbd6b1d101a581c92d6dadc3a0cbe1fcda50c6dbd5f1fcdca42c9994",
        hexDigest "e0661a92ba7141d64ea34f173cccc90b0d438c2305af3eb9288c00485c6b8c56",
        hexDigest "0f39c45f785dd598e2aa99e0d4167f1bfd7ec1d9bd22b317ddece23df0b2f177",
        hexDigest "d63c87ac3c263da7cbb7676593893443f63532dbcb47dd9e58ffd98ddb17ae37",
        hexDigest "05e5daa2fe87387889042fdd71fa6c0e2cb3be7fa28e59a421bb951aac82ba57",
        hexDigest "c942ebeba7aa59a1cbbda645590bdbfa21d33ceb15ed475d605c41ce4b6bce1d",
        hexDigest "b85124e001840ecacfd88482357c53cf557fafa27ae3ba7ad92b36ac2e5e53f9",
        hexDigest "1091e2f7d41c231e717d9df992ba945d8e11ee90a0383067b85b9adb3958807d",
        hexDigest "64ad2f8cc11dc5e3d0276800805d14d037219e256c9b04fd83d9c930762a07c5",
        hexDigest "eaad187b01ae9118656d311d445cde41df5a8804f5f1b4096d4bf054ba56e648",
        hexDigest "6b8c9c3e991f41356a188f85b934751b9e73956d61cf498b7165189b3908981d",
        hexDigest "d66e1ba72d8f96d7d4784dad1b2c8fe25fa6eb8493bdfadefc00f5e7adb4d285",
        hexDigest "d582cdfc867590a7e4e8596566b179116831756b426169554e806b5f0637a246",
        hexDigest "39ec9ff9e303ffff891361d7522f17f4387287891ce9b6617f4baf56a4fd67e3",
        hexDigest "ad19516e1f2acda9ad5d27731d863b02c090ba33378863d23bf8e7f0b29847c9",
        hexDigest "a851be49a7282f534981ad3accd74e81c13c1d1a3b923384194a224e14394321",
        hexDigest "a3e52b1442ed559bd6072cbac521f1fd3c341facbe4652ea89fbe108db6526c0",
        hexDigest "abd6de7c1d58aa98ffdbd3d134dd4d96cbd837cff255dfcbbf387791e86676d4",
        hexDigest "2ffdec4014c9c1eddb1901dd903be9f1f4cdd7bbcf13f5f5d34162c87107ca60",
        hexDigest "1d9fef9c0ec0bbb718946e1ba2b8e54d9532c066cfb130350ccbe82b8303ca07",
        hexDigest "a72eb61b2051a3abc7677a7b8e9f172a1319eaf6e8e7b0f990c21857033e5c99",
        hexDigest "99c544e1230bca8e8d52f20e584da1d5877b7a6583870573f3fd92c528c0064f",
        hexDigest "a93b4e236284e82eb289e46e25fc0ba8be2d693f9eee991eca84bc16c20f286e",
        hexDigest "e9f7649efb7a3a1eeb025140db76e08e32ea590978d54c36d39f6ce9987ec173"]
      apkNew := hexDigest "d1602724556e9cd8b88c739c26db44edc842da7760b7f7a1afce7f803a3d0254"
      valueNew := 0x0
      rcmNew := hexDigest "702140d71efeac5424e49f4b289049435fb9a14812097e396979ffcb79878214" }]

/-- The public input of vector `fourActions`. -/
def fourActionsPublic : Statement 4 where
  sighash := hexDigest "0f3af4a19fa965695a4e56d5a4ca66d64edd479f171e36b71ed7a4b95bbed15b"
  anchor := hexDigest "590ebabf5e96f071d0e5ec770b920455cdde2335fd9c200fcc937a085f0190c6"
  valueBalance := 0x4000000000003040
  enableSpends := true
  enableOutputs := false
  nullifiers := #v[
    hexDigest "0096a295317f2f69eb70a9cacc8d9651410d7db56545f4559ca38b2eab45573a",
    hexDigest "49e454823730766b76831c9abb69385401ba95bd429de33d7434b0cbc2eefbea",
    hexDigest "9ff047dde41fdbdc2d8f29dd6a847f9f51d8e97c44f539771dfb2da0d302cbc4",
    hexDigest "31372299347109162070e34cfed8427183909cc5aaecc6833d6fa8fc388b1823"]
  newCommitments := #v[
    hexDigest "1f73a17e8a060a362be29426275ace72ef52c758a20a599d1f943d9c1b7a82be",
    hexDigest "555d5ec6d39636334bb513ba1efb9845ff41cf93f55de99131271b6f3b2f3f29",
    hexDigest "b25cbb6cd5f5883b00e8bb98516ce0c5a01769caf710fa92f7c71f9bf3e54bff",
    hexDigest "9f31923250a182c71f9263ff779c9e97eff99c966536e11baa5ea5568b718819"]

/-- The public input string of vector `fourActions`, 336 bytes. -/
def fourActionsBytes : List Byte := hexBytes (String.join [
  "0f3af4a19fa965695a4e56d5a4ca66d64edd479f171e36b71ed7a4b95bbed15b",
  "590ebabf5e96f071d0e5ec770b920455cdde2335fd9c200fcc937a085f0190c6",
  "403000000000004001000000000000000096a295317f2f69eb70a9cacc8d9651",
  "410d7db56545f4559ca38b2eab45573a1f73a17e8a060a362be29426275ace72",
  "ef52c758a20a599d1f943d9c1b7a82be49e454823730766b76831c9abb693854",
  "01ba95bd429de33d7434b0cbc2eefbea555d5ec6d39636334bb513ba1efb9845",
  "ff41cf93f55de99131271b6f3b2f3f299ff047dde41fdbdc2d8f29dd6a847f9f",
  "51d8e97c44f539771dfb2da0d302cbc4b25cbb6cd5f5883b00e8bb98516ce0c5",
  "a01769caf710fa92f7c71f9bf3e54bff31372299347109162070e34cfed84271",
  "83909cc5aaecc6833d6fa8fc388b18239f31923250a182c71f9263ff779c9e97",
  "eff99c966536e11baa5ea5568b718819"])

#guard decide (Relation 2 twoActionsPublic twoActionsWitness)
#guard decide (Relation 4 fourActionsPublic fourActionsWitness)

-- The public input string, and the 64-bit words a verifier gives.
#guard twoActionsPublic.encode == twoActionsBytes
#guard fourActionsPublic.encode == fourActionsBytes
#guard twoActionsBytes.length == 8 * publicWordCount 2
#guard fourActionsBytes.length == 8 * publicWordCount 4
#guard encodePublic fourActionsPublic 0 == 0x6965a99fa1f43a0f
#guard encodePublic fourActionsPublic 8 == 0x4000000000003040
#guard encodePublic fourActionsPublic 9 == 1
#guard encodePublic fourActionsPublic 10 == 0x692f7f3195a29600

-- The witness, as bits: as many as `witnessBitCount` says, the first of them `ak`'s, and the first
-- Action's value after `ak`, `nk` and its diversifier.
#guard 8 * twoActionsWitness.encode.length == witnessBitCount 2
#guard 8 * fourActionsWitness.encode.length == witnessBitCount 4
#guard (List.range 8).map (witnessBits fourActionsWitness) ==
  [true, true, false, false, true, false, false, false]
#guard (List.range 8).map (fun i => witnessBits fourActionsWitness (8 * 75 + i)) ==
  [true, true, true, false, false, false, false, false]

/-! ## What the relation refuses: each case changes one thing of a vector -/

-- An output of non-zero value with outputs disabled.
#guard !decide (Relation 2
  { twoActionsPublic with enableOutputs := false } twoActionsWitness)
-- A spend of non-zero value with spends disabled.
#guard !decide (Relation 4
  { fourActionsPublic with enableSpends := false } fourActionsWitness)
-- A value balance one too large.
#guard !decide (Relation 4
  { fourActionsPublic with valueBalance := fourActionsPublic.valueBalance + 1 } fourActionsWitness)
-- Values that balance modulo `2 ^ 64` and not over the integers: `2 ^ 64 - 1` is not `-1`.
#guard !decide (ValueBalanceHolds { twoActionsPublic with valueBalance := 0xffffffffffffffff }
  { twoActionsWitness with
    actions := twoActionsWitness.actions.map ({ · with valueNew := 0 }) })
-- Another anchor.
#guard !decide (Relation 4
  { fourActionsPublic with anchor := twoActionsPublic.anchor } fourActionsWitness)
-- Another nullifier.
#guard !decide (Relation 4
  { fourActionsPublic with
    nullifiers := fourActionsPublic.nullifiers.set 2 fourActionsPublic.nullifiers[0] }
  fourActionsWitness)
-- Another new commitment.
#guard !decide (Relation 4
  { fourActionsPublic with
    newCommitments := fourActionsPublic.newCommitments.set 2 fourActionsPublic.newCommitments[0] }
  fourActionsWitness)
-- Another `ak`, which only `ivk` reads.
#guard !decide (Relation 4 fourActionsPublic
  { fourActionsWitness with ak := twoActionsWitness.ak })
-- A spend of non-zero value at another position than its note's.
#guard !decide (Relation 4 fourActionsPublic
  { fourActionsWitness with
    actions := fourActionsWitness.actions.set 1
      { fourActionsWitness.actions[1] with position := 3 } })

/-! ## What it accepts, and might not be expected to -/

-- A spend of value zero at any position: its note need not be in the tree.
#guard decide (Relation 4 fourActionsPublic
  { fourActionsWitness with
    actions := fourActionsWitness.actions.set 2
      { fourActionsWitness.actions[2] with position := 3 } })
-- **ANY SIGHASH. Spend authority is not checked**: this witness, with no signature in it,
-- meets the relation on a sighash nobody signed.
#guard decide (Relation 4
  { fourActionsPublic with sighash := twoActionsPublic.sighash } fourActionsWitness)

end TransactionWithoutSpendAuthority.TransactionVectors
