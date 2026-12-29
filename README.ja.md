# ssz-asm

[![CI](https://github.com/thecatblake/ssz-asm/actions/workflows/ci.yml/badge.svg)](https://github.com/thecatblake/ssz-asm/actions/workflows/ci.yml)
[![Lean v4.37.0](https://img.shields.io/badge/Lean-v4.37.0-blue.svg)](lean-toolchain)

[English](README.md) | 日本語

Ethereum の [SSZ](https://github.com/ethereum/consensus-specs/blob/master/ssz/simple-serialize.md)
を x86-64 アセンブリで実装し、[Kraken](https://github.com/AeneasVerif/kraken) の x86-64 意味論のもとで
[EthLib](https://github.com/ethereum/EthLib) の SSZ 仕様への refinement を Lean で証明したものです。

固定した型の集合について、型ごとに 1 手続きで `serialize`、`deserialize`、`hash_tree_root`
(SHA 拡張命令による SHA-256 を含む)を実装しています。その上に、型に依存しない手続き
(コピー、長さ検査つきコピー、バイト列のノードへの詰め込み、任意個のノードの merkleization、長さの mix-in)があり、バイトベクタ・バイトリスト、
`uint128`/`uint256`、ビットベクタ・ビットリスト、固定長の部品からなるベクタ・リスト・コンテナの
`serialize`・`hash_tree_root`・`deserialize` を与えます。各手続きは EthLib に対して証明され、
[`asm/ssz.s`](asm/ssz.s) に出力され、テストベクタで EthLib と比較されます。どの型について何が証明済みで、
何が呼び出し側に残っているかは、下の表と[対象](#対象)に書いてあります。

## 進捗

<picture><source media="(prefers-color-scheme: dark)" srcset="docs/progress-dark.svg"><img src="docs/progress-light.svg" alt="進捗表。uint8, uint16, uint32, uint64, boolean, Bytes32, Checkpoint について、serialize・deserialize・hash_tree_root のそれぞれで、アセンブリ実装・refinement の証明・差分テストがすべて完了。2 ノードの SHA-256(mix_in_length を含む)と、有界木の merkleization も同様。任意サイズの型(ByteVector[N], uint128, uint256, ByteList[N], Bitvector[N], Bitlist[N], 固定長要素の Vector と List, 固定長フィールドのコンテナ)は、serialize と hash_tree_root のアセンブリと差分テストが完了。ByteVector[N]・uint128・uint256 は 3 列すべて完了。ByteList[N] は serialize と deserialize が完了し、hash_tree_root は証明済みの 2 回の呼び出しで、その順序づけは呼び出し側。それ以外は証明が部分的。deserialize は固定長の部品からなるベクタとコンテナで部分的、ビットベクタ・ビットリスト・要素のリストは未対応。可変長の要素やフィールド、Union、progressive / compatible 系の型は対象外。"></picture>

- **asm**: 手続きを Lean の中で(Kraken の構文で)書き、`asm/ssz.s` に出力した
- **proof**: EthLib の仕様への refinement を Lean で証明した(`sorry` なし、標準公理のみ)
- **test**: 差分テストの全ベクタで出力が EthLib と一致した(CI、x86-64)

## 全体の構成

```mermaid
flowchart LR
  spec["<b>EthLib</b><br/>Ssz.serialize / deserialize / hashTreeRoot<br/>Sha256.hash<br/><i>実行可能な仕様(コミット固定)</i>"]
  prog["<b>SszAsm.Lib.lib</b><br/>Lean の値としての x86-64 プログラム<br/><i>Kraken の構文</i>"]
  sem["<b>Kraken</b><br/>x86-64 意味論・System V の呼出し/復帰<br/><i>コミット固定・信頼する</i>"]
  asm["<b>asm/ssz.s</b><br/>GNU アセンブラのソース"]
  bin["x86-64 CPU 上の<br/>機械語"]

  prog -- "45 個の定理(lake build が検査)<br/>sorry なし・標準公理のみ" --> spec
  sem -. "意味を与える" .-> prog
  prog -- "Kraken.X64.toATT で出力<br/>CI: バイト単位で一致・パースし直して一致" --> asm
  asm -- "as + ld(信頼する)" --> bin
  bin -- "差分テスト: EthLib が計算した 3730 ベクタ" --> spec
```

- **証明したこと**(上の実線): 各エントリポイントについて
  [`SszAsm/Lib.lean`](SszAsm/Lib.lean) に定理 `CallSpec lib (some "entry") ra Pre Post` があります。
  意味は「System V の事前条件 `Pre` を満たす状態で `entry` から実行を始めると、機械は必ず戻り番地に到達し、
  そのとき出力バッファの内容は EthLib の関数が返す値とちょうど一致し、callee-saved レジスタとそれ以外のメモリは
  変化せず、`rax` は所定の戻り値である」です。停止性も主張に含まれます(全正当性)。
- **検査したが証明していないこと**: `asm/ssz.s` が定理の対象のプログラムであること(`make asm-check`)、
  アセンブルしたコードがテストベクタ上で EthLib と一致すること(`make test`)。

## 固定した版

| | 版 |
|---|---|
| Lean | `leanprover/lean4:v4.37.0`([`lean-toolchain`](lean-toolchain)。両依存と同じツールチェイン) |
| EthLib | [`937f8053c5845f393790db13f0a13c3fc7f6b770`](https://github.com/ethereum/EthLib/tree/937f8053c5845f393790db13f0a13c3fc7f6b770)。仕様は `EthLib/Serialization/Ssz` と `EthLib/Cryptography/Hash/Sha256.lean` |
| Kraken | [`0ed346cb96b11324208bfecc55392edd8e5a25c7`](https://github.com/AeneasVerif/kraken/tree/0ed346cb96b11324208bfecc55392edd8e5a25c7) |
| ABI | System V AMD64 |

両コミットは [`lakefile.toml`](lakefile.toml) と [`lake-manifest.json`](lake-manifest.json) で固定しています。
manifest が別のコミットを指していると CI が失敗します。

## 対象

### 型とサイズ

| SSZ の型 | EthLib の記述子 | エンコード | メモリ/レジスタ上の値 |
|---|---|---|---|
| `uint8`, `uint16`, `uint32`, `uint64` | `.uint 1`, `.uint 2`, `.uint 4`, `.uint 8` | 1, 2, 4, 8 バイト | `rsi` で値渡し(下位ビットのみ使用。上位ビットは ABI が未規定なので無視する)。メモリ上はリトルエンディアン |
| `boolean` | `.bool` | 1 バイト | C の `bool`: `rsi` の下位バイトが 0 か 1。メモリ上は 1 バイト |
| `Bytes32` | `.byteVector 32` | 32 バイト | `uint8_t[32]`、ポインタ渡し |
| `Checkpoint` | `.container ["epoch", "root"] [.uint 8, .byteVector 32]` | 40 バイト | `struct { uint64_t epoch; uint8_t root[32]; }`(40 バイト、パディングなし)、ポインタ渡し |

`Checkpoint` はコンセンサス層のコンテナで、対象とした唯一の複合型です。
その `hash_tree_root` が、ここでハッシュ計算を必要とする唯一の root です。

### 手続き

C のプロトタイプは [`test/ssz.h`](test/ssz.h) にあります。`T` は上の 7 つの型です。

| 手続き | 証明した内容 | [`SszAsm/Lib.lean`](SszAsm/Lib.lean) の定理 |
|---|---|---|
| `size_t ssz_serialize_T(uint8_t *out, T value)` | `Ssz.serialize` を書き込み、長さを返す | `serialize_uint8` … `serialize_checkpoint` |
| `int ssz_deserialize_T(T *out, const uint8_t *in, size_t len)` | 任意の `len` バイトに対する `Ssz.deserialize`: EthLib が受理するときに限り 0 を返して値を書き、それ以外は 1 を返して何も書かない | `deserialize_uint8` … `deserialize_checkpoint` |
| `void ssz_hash_tree_root_T(uint8_t out[32], T value)` | `Ssz.hashTreeRoot` | `hashTreeRoot_uint8` … `hashTreeRoot_checkpoint` |
| `void ssz_hash_pair(uint8_t out[32], const uint8_t in[64])` | 64 バイトの `Sha256.hash`、すなわち `Ssz.combine left right` | `hashPair`, `hashPair_combine` |

SHA-256 は SHA 拡張命令(`sha256rnds2`, `sha256msg1`, `sha256msg2`)で、ちょうど 64 バイトのメッセージ
(データ 1 ブロック + 定数のパディングブロック)について実装しています。
対象の型の merkleization が使うメッセージ長はこれだけです。

### 任意サイズの型

次の手続きは型に依存しません。

| 手続き | 証明した内容 | [`SszAsm/Lib.lean`](SszAsm/Lib.lean) の定理 |
|---|---|---|
| `size_t ssz_serialize_bytes(uint8_t *out, const uint8_t *in, size_t n)` | `n` バイトのコピー。`n` を返す。値がメモリ上でエンコードそのものとして保持されていれば、これが `Ssz.serialize` | `serialize_bytes`, `serialize_encoded`, `serialize_byteVector`, `serialize_byteList`, `serialize_uintN` |
| `int ssz_deserialize_bytes(uint8_t *out, const uint8_t *in, size_t len, size_t size)` | `len = size` なら 0 を返して入力をコピーし、そうでなければ 1 を返して何も書かない。そのサイズの入力がすべて正しい固定長の型では、これが `Ssz.deserialize` | `deserialize_bytes`, `deserialize_fixed`, `deserialize_byteVector`, `deserialize_uintN` |
| `int ssz_deserialize_bytelist(uint8_t *out, const uint8_t *in, size_t len, size_t limit)` | `len ≤ limit` なら 0 を返して入力を `out` の先頭にコピーし、そうでなければ 1 を返して何も書かない。これが `ByteList[limit]` の `Ssz.deserialize` | `deserialize_bytelist`, `deserialize_byteList` |
| `void ssz_hash_tree_root_bytes(uint8_t *out, const uint8_t *in, size_t len, uint8_t *work, size_t count, size_t depth)` | `len` バイトをゼロ埋めして `count` 個のノードに詰め、その上の深さ `depth` の木のルートを書く。`ByteVector[N]`・`uint128`・`uint256` ではこれが `Ssz.hashTreeRoot`。一般には `Ssz.merkleizeBoundedUnchecked (packBytes data) (some capacity)` | `hash_tree_root_bytes`, `hash_tree_root_packed`, `hash_tree_root_byteVector`, `hash_tree_root_uintN` |
| `void ssz_mix_in_length(uint8_t *out, uint8_t *pair, size_t length)` | `pair` はルートとそれに続く空き 32 バイト。そこに長さを書き、`Ssz.mixIn root length` を `out` に書く | `mix_in_length`, `hash_tree_root_byteList` |
| `void ssz_merkleize(uint8_t *work, size_t count, size_t depth)` | `count ≥ 1` 個のノード上の有界木のルート `Ssz.subtreeAt chunks depth 0`。`depth = depthFor capacity` のとき `Ssz.merkleizeBoundedUnchecked chunks (some capacity)` に等しい | `merkleize`, `merkleize_bounded`, `merkleize_empty` |
| `void ssz_hash_pair(uint8_t out[32], const uint8_t in[64])` | `Ssz.mixIn root word`(リストのルートの最後の一手) | `hashPair_mixIn` |
| `void ssz_zero(uint8_t *out, size_t n)` | `n` バイトのゼロ(最後のノードのパディング) | `zero` |

`ssz_merkleize` は呼び出し側が用意したバッファの中で動きます。作業用 64 バイト、`count` 個のノード、
さらに 32 バイトです。ノードをその場でレベルごとに `depth` 回畳み、奇数個のレベルは、そのレベルの
全ゼロ部分木のルート(作業用バイトに保持)で埋めます。ルートは `work + 64` に残ります。
定理は任意の `count ≥ 1` と任意の `depth` を扱います(ループは EthLib の `foldUpTo` に対する帰納法で証明)。

`ssz_hash_tree_root_bytes` は 4 回の呼び出しです。`ssz_zero` と `ssz_serialize_bytes` がノードを
`work + 64` に並べ、`ssz_merkleize` がそこにルートを残し、`ssz_serialize_bytes` がそれを `out` にコピーします。
`ssz_mix_in_length` は 1 回の書き込みを挟んだ 2 回の呼び出し(`ssz_zero` と `ssz_hash_pair`)です。
どちらも呼び出し先の定理から証明しているので、ノードへの詰め込みは検証済みプログラムの一部です。

各型での使い方:

| SSZ 型 | メモリ上の値 | `serialize` | `hash_tree_root` のノード | capacity(ノード数) | mix in |
|---|---|---|---|---|---|
| `ByteVector[N]` | `uint8_t[N]` | コピー。**証明済み**(`serialize_byteVector`) | バイト列をゼロ埋め。**証明済み**(`hash_tree_root_byteVector`) | `⌈N/32⌉` | – |
| `uint128`, `uint256` | 16 / 32 バイト、リトルエンディアン | コピー。**証明済み**(`serialize_uintN`) | バイト列をゼロ埋め。**証明済み**(`hash_tree_root_uintN`) | 1 | – |
| `ByteList[N]` | `n ≤ N` バイト | コピー。**証明済み**(`serialize_byteList`) | バイト列をゼロ埋め。**証明済み**(`hash_tree_root_packed`) | `⌈N/32⌉` | `n`。**証明済み**(`mix_in_length`) |
| `Bitvector[N]` | 下位ビットから詰めた `⌈N/8⌉` バイト | コピー(`serialize_encoded`) | 詰めたバイト列をゼロ埋め | `⌈N/256⌉` | – |
| `Bitlist[N]` | エンコード: 区切りビット付きで詰めたビット列。ルート用: 区切りビットなし | コピー(`serialize_encoded`) | 詰めたビット列をゼロ埋め | `⌈N/256⌉` | ビット数 |
| `Vector[T, N]`, `List[T, N]`(`T` は基本型) | 要素のエンコードを並べたもの | コピー(`serialize_encoded`) | 同じバイト列をゼロ埋め | `⌈N·size(T)/32⌉` | リスト: 要素数 |
| `Vector[T, N]`, `List[T, N]`(`T` は固定長の複合型) | 要素のエンコードを並べたもの | コピー(`serialize_encoded`) | 各要素のルート | `N` | リスト: 要素数 |
| 固定長フィールドのコンテナ | フィールドのエンコードを並べたもの | コピー(`serialize_encoded`) | 各フィールドのルート | フィールド数 | – |

ここで証明されていること・いないこと:

- **アセンブリについて証明済み**: コピー、ゼロ埋め、マークル木の全体
  (`merkleize_bounded`: 出力は `Ssz.merkleizeBoundedUnchecked chunks (some capacity)`)、
  バイト列のノードへの詰め込み(`hash_tree_root_packed`: ノードは `Ssz.packBytes data`)、
  長さの mix-in(`mix_in_length`)。
- **1 回の呼び出しで端から端まで証明済み**: `ByteVector[N]`(`hash_tree_root_byteVector`)と
  `uint128`/`uint256`(`hash_tree_root_uintN`)の `hash_tree_root`。`out` に書かれる 32 バイトは
  値の `Ssz.hashTreeRoot` です。
- **`ByteList[N]`**: 2 回の呼び出しです。`hash_tree_root_packed` が
  `Ssz.merkleizeBoundedUnchecked (packBytes data) (some ⌈N/32⌉)` を、`mix_in_length` が
  `Ssz.mixIn root length` を与え、これが `Ssz.hashTreeRoot` であることを `hash_tree_root_byteList` が述べます。
  1 回目の出力を 2 回目に渡すのは呼び出し側で、そこは機械語についての定理ではありません。
- **EthLib が証明済みで、そのまま使うもの**: これらの型の `Ssz.hashTreeRoot` がその式に等しいこと。
  `Ssz.hashTreeRoot_byteVector`, `_byteList`, `_bitVector`, `_bitList`, `_vector_basic`,
  `_vector_composite`, `_list_basic`, `_list_composite`, `_container`, `_uint_eq_byteVector`。
  空リストにはノードがありませんが、その木がゼロノード 1 個の木と等しいことを `merkleize_empty` が示します。
- **呼び出し側に残り、テストはしているが証明していないもの**(上記以外の型): 詰め込むとノードになる
  バイト列を用意すること(ビットベクタ・ビットリストの詰めたビット列(区切りビットなし)、複合型の要素や
  フィールドのルート)、およびリストでの 2 回目の呼び出し。基本型の要素のベクタ・リストでは、そのバイト列は
  要素のエンコードであり、当てはまる定理は `hash_tree_root_packed` と EthLib の
  `hashTreeRoot_vector_basic` / `_list_basic` です。
  [`test/difftest.c`](test/difftest.c) の `root_of_nodes` がこれを行い、データに触れるのは検証済みの手続きだけです。
  `serialize_encoded` と書いた行では、「メモリ上のバイト列が値の `Ssz.serialize` である」ことは定理の仮定であり、
  結論ではありません。
- **`ByteList[N]` の `deserialize`**: `ssz_deserialize_bytelist` は長さを上限と(符号なしで)比較してコピーします。
  2^32 バイト未満の入力について、これが `Ssz.deserialize` であること(EthLib が受理するときに限り 0 を返し、
  `out` の先頭にバイト列を書く)を `deserialize_byteList` が証明しています。
- **固定長の型の `deserialize`**: `ssz_deserialize_bytes` は長さを検査してコピーします。`ByteVector[N]`
  (`deserialize_byteVector`)と `uint128`/`uint256`(`deserialize_uintN`)については、これが
  `Ssz.deserialize` であること(EthLib が受理するときに限り 0 を返して値を書き、それ以外は 1 を返して
  何も書かない)を証明しています。`deserialize_fixed` は、well-formed な任意の固定長の型について、
  「そのサイズの入力を EthLib がすべて受理する」という仮定 1 つのもとで同じことを証明します。
  この仮定は整数とバイトベクタからなるベクタやコンテナでは成り立ち(`Vector[uint64, 5]`、
  `Vector[Bytes32, 3]`、コンテナでテスト済み)ますが、型ごとには証明していません。
  `boolean` やパディングビットのある `Bitvector` を含む型では成り立ちません。
- **未実装**: `Bitlist`・`List`・`Bitvector` の `deserialize`。
  区切りビット、パディングビット、要素数の検査はアセンブリにありません。

### 対象外(未対応)

- `Bitlist`・`List`・`Bitvector` の `deserialize`、および正しい長さでも不正なエンコードが
  ありうる固定長の型(`boolean` を含むもの)の `deserialize`
- ビットベクタ・ビットリスト・ベクタ・リスト・コンテナの、1 回の呼び出しでのルート計算
  (ノードのバイト列は呼び出し側が用意する)
- ベクタ・リスト・コンテナの中の可変長のもの(オフセットを読み書きしない)
- `Union`、および EthLib の `Desc` にある progressive / compatible 系の型
- 型記述子で駆動する汎用コーデック(ノード、capacity、長さを mix in するかどうかは呼び出し側が決める)
- 値の検証(`Bitvector` の未使用ビットがゼロであること、ベクタ内の boolean が 0 か 1 であること、
  リストが上限以内であること)
- 64 バイト以外の SHA-256
- SHA-NI のない CPU(フォールバックも、ライブラリ内での CPU 機能検査もない)
- 入力と出力のバッファが重なる呼び出し(事前条件で分離を要求している)
- 定数時間性・性能・サイドチャネル(何も主張しない)。`ssz_serialize_bytes` と `ssz_zero` はバイト単位のループです

## 信頼する前提

定理は Lean のカーネルが検査します。以下は前提であり、ここでは証明していません。

1. **Lean** とその標準公理 `propext`, `Classical.choice`, `Quot.sound`。
   それ以外の公理、`sorry`、`native_decide` は使っていません。
   [`SszAsm/Axioms.lean`](SszAsm/Axioms.lean) が全トップレベル定理に `#guard_msgs` 付きの `#print axioms` を
   実行するので、どれかが他のものに依存すると `lake build` が失敗します。
2. **EthLib が仕様であること。** 定理は固定コミットの EthLib が定義する `Ssz.serialize`, `Ssz.deserialize`,
   `Ssz.hashTreeRoot`, `Sha256.hash` そのものについて述べています。仕様の書き換え・ラップ・再定義はしていません。
3. **Kraken の x86-64 モデル**: 使用した各命令(SSE・SHA-NI を含む)の意味論、メモリモデル、
   System V の述語 `SysV.Call` / `SysV.Ret`。モデルの誤りは定理の意味の誤りになります。
4. **レイアウトの仮定。** 各定理は `[WellFormedLayout lib]` を仮定します。プログラムがアドレス空間のどこかに、
   各命令にサイズが与えられ、オーバーフローせず、ラベルが重複せずに配置されている、という仮定です。
   アセンブラの実際の配置がそのようなレイアウトであることは仮定しています。
5. **出力・アセンブル・リンク。** `asm/ssz.s` は、検証対象外のヘッダとフッタ(`.text`, `.globl`, `.type`,
   `.note.GNU-stack`)の間に `Kraken.X64.toATT lib` を置いたものです。プリンタと GNU `as` が各命令を、
   Kraken がモデル化した挙動を持つエンコードにすることは信頼しています。CI は、このファイルがプリンタの出力と
   バイト単位で一致すること、および Kraken のパーサで読み戻すと `lib` と一致することの 2 点を検査します。
6. **呼び出し側が事前条件を満たすこと**: System V の呼び出しであること(スタック整列、`DF = 0`、
   戻り番地がスタック上にある)、出力バッファ・入力・スタックが互いに重ならず所定のサイズであること、
   `bool` の引数が 0 か 1 であること、`ssz_hash_tree_root_checkpoint`・`ssz_hash_pair`・`ssz_merkleize` については
   CPU が SHA-NI・SSSE3・SSE4.1 を持つこと。`ssz_merkleize` では、作業バッファが 64 + 32·count + 32 バイトあり、
   `count ≥ 1` で、戻り番地の下にスタックが 48 バイト空いていること(`ssz_deserialize_bytes` と
   `ssz_deserialize_bytelist` では 16 バイト、`ssz_hash_tree_root_bytes` では 112 バイト、`ssz_mix_in_length` では 32 バイト)。
   バイトベクタ・バイトリスト・幅の広い整数以外の型では、ノードのバイト列を用意して
   手続きを順に呼ぶのも呼び出し側です([任意サイズの型](#任意サイズの型))。この部分はテストのみで、証明していません。
7. **テストハーネス**([`test/difftest.c`](test/difftest.c)、C コンパイラ、ベクタ生成器
   [`scripts/Vectors.lean`](scripts/Vectors.lean))。テストについてのみ。

## 再現手順

```sh
lake exe cache get   # ビルド済み mathlib
lake build           # 全証明と公理監査を検査
make check           # sorry/axiom なし、asm/ssz.s が検証済みプログラムであること
make vectors         # EthLib が計算するテストベクタ -> build/vectors.txt
make test            # 差分テスト。SHA-NI のある x86-64 CPU が必要
make test-qemu       # 同じものを qemu-user (-cpu max) で。ARM マシンなど
```

CI([`.github/workflows/ci.yml`](.github/workflows/ci.yml))はこれらすべてを x86-64 のランナーで実行します。
差分テストは、ランナーの CPU に SHA-NI があれば実機で、なければ `qemu-x86_64 -cpu max` で実行し、
どちらで実行したかはログに出ます。

テストは 3730 ケースです。固定の 7 型(754 ケース)では、`serialize` と `hash_tree_root` に境界値と乱数値、
`deserialize` に正しいエンコード・長さ 0 から 4 バイト超過までのすべての誤った長さ・(`boolean` では)不正なバイト、
そして `ssz_hash_pair` の入力 48 個。任意サイズの型(2976 ケース)では、固定長のものの `deserialize`
(正しい長さと 5 通りの誤った長さの入力)、`ByteList[1, 5, 31, 32, 33, 64, 90]` の `deserialize`
(上限以内と上限超過の入力)、そして次の型の `serialize` と `hash_tree_root`
(`ssz_hash_tree_root_bytes` と `ssz_mix_in_length` 経由、および構成部品経由の 2 通り):
`ByteVector[1, 4, 20, 31, 33, 48, 64, 96]`、`uint128`、`uint256`、空から満杯までの `ByteList[100]`、
`Bitvector[1 … 300]`、`Bitlist[300]`、`Vector[uint64, 5]`、`List[uint64, 10]`、`Vector[Bytes32, 3]`、
`List[Checkpoint, 4]`、5 フィールドのコンテナ。期待値は
`Ssz.serialize` と `Ssz.hashTreeRoot` が計算し、入力は EthLib を使わずに作ります。
値渡しの引数はレジスタの未使用上位ビットにゴミを入れて渡し、出力バッファはすべてガードバイトで挟んでいます。

x86-64 の機械がなくても、コンテナで実行できます。

```sh
docker run --rm -v "$PWD":/w -w /w debian:trixie-slim sh -c \
  'apt-get update && apt-get install -y qemu-user gcc-x86-64-linux-gnu make &&
   make test-qemu CC=x86_64-linux-gnu-gcc'
```

## リポジトリの構成

| パス | 内容 |
|---|---|
| [`SszAsm/Lib.lean`](SszAsm/Lib.lean) | プログラム全体 `lib` と 45 個のトップレベル定理 |
| [`SszAsm/Axioms.lean`](SszAsm/Axioms.lean) | 公理監査(ビルドの一部) |
| [`SszAsm/Serialize.lean`](SszAsm/Serialize.lean), [`Deserialize.lean`](SszAsm/Deserialize.lean), [`DeserializeSmall.lean`](SszAsm/DeserializeSmall.lean) | 基本型のコーデックとその証明 |
| [`SszAsm/Copy.lean`](SszAsm/Copy.lean), [`CopyRoot.lean`](SszAsm/CopyRoot.lean) | ワード単位のコピー([`tools/gen_copy.py`](tools/gen_copy.py) が生成。他のファイルと同じく Lean が検査) |
| [`SszAsm/RootLeaf.lean`](SszAsm/RootLeaf.lean), [`Root.lean`](SszAsm/Root.lean) | `hash_tree_root` |
| [`SszAsm/Bytes.lean`](SszAsm/Bytes.lean), [`Zero.lean`](SszAsm/Zero.lean) | `ssz_serialize_bytes` と `ssz_zero`(バイト単位のループ) |
| [`SszAsm/DeserializeBytes.lean`](SszAsm/DeserializeBytes.lean) | `ssz_deserialize_bytes`, `ssz_deserialize_bytelist`: 長さ検査のあとコピーを呼ぶ |
| [`SszAsm/RootBytes.lean`](SszAsm/RootBytes.lean), [`MixIn.lean`](SszAsm/MixIn.lean) | `ssz_hash_tree_root_bytes` と `ssz_mix_in_length`: 検証済みの手続きの呼び出しでできた手続き |
| [`SszAsm/Pack.lean`](SszAsm/Pack.lean) | 作業バッファに並べたノードが `Ssz.packBytes` であること、長さのワード |
| [`SszAsm/Merkle/`](SszAsm/Merkle) | `ssz_merkleize`: 手続きとそのループ(`Proc.lean`)、バッファ上の計算と EthLib の上向きの畳み込みとの対応(`Walk.lean`)、`Ssz.subtreeAt` に対する定理(`Spec.lean`)、1 つの領域内でのハッシュ(`Region.lean`) |
| [`SszAsm/Call.lean`](SszAsm/Call.lean) | `CallSpec` を持つ手続きへの `call` の推論 |
| [`SszAsm/Types.lean`](SszAsm/Types.lean) | EthLib におけるバイトベクタ・バイトリスト・幅の広い整数のエンコードとデコード |
| [`SszAsm/Sha/`](SszAsm/Sha) | SHA-NI による SHA-256: ラウンド、メッセージスケジュール、バイト順、64 バイトメッセージ |
| [`SszAsm/Spec.lean`](SszAsm/Spec.lean), [`SpecRoot.lean`](SszAsm/SpecRoot.lean) | これらの型における EthLib の関数についての事実 |
| [`asm/ssz.s`](asm/ssz.s) | アセンブリ([`scripts/Emit.lean`](scripts/Emit.lean) が生成) |
| [`test/`](test), [`scripts/Vectors.lean`](scripts/Vectors.lean) | 差分テスト |
