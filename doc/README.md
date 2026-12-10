# 論文

数学的な論文は、このディレクトリにまとめる。

| 論文 | TeX | PDF |
|---|---|---|
| Markov スペクトラムに含まれる区間について（執筆中） | [paper.tex](paper.tex) | [paper.pdf](out/paper.pdf) |
| Freiman 半直線の Schecker 型証明 | [lemma2_schecker.tex](lemma2_schecker.tex) | [lemma2_schecker.pdf](out/lemma2_schecker.pdf) |

`paper.tex` は後続被覆の共通原理を解説する草稿で、局所許容区間の被覆と Hall の半直線より下の内点を扱う節は執筆中。
`lemma2_schecker.tex` は Freiman 半直線の詳細な証明と、付録Aで実装との対応を説明する。
`out/` にはコンパイル出力を置く。

実装・証明書・実行方法は [Freiman/](../old/Freiman/README.md) と
[現行の検証手順](VERIFICATION.md)、形式検証は [Lean/](../Lean/README.md) を参照。
拡張された内点区間の論証は [old/V1/PROOF.md](../old/V1/PROOF.md) にある。

`prepare.py` の入力設定例は [examples/](examples/) に置く。
