[← MathDiscovery](https://github.com/spikeyang1030-maker/MathDiscovery)　**002**　·　Nonlinear control　·　[中文](#中文)

# A loop criterion for continuous steering

**We prove five equivalent conditions for continuous steering in Lean 4.** Under the small-control local controllability assumptions below, continuous null selection through zero is equivalent to finding a regular return in the connected component of zero for every positive time and budget.

**主要成果**　证明回路连通性等价定理。在下述假设下，连续选取归零控制的问题可化为检查零控制所在的连通分支是否包含正则回路。Lean 4 本地检查已通过，待独立复现。

[**Theorem in Lean**](Loops/Theorem.lean#L79-L95)　·　[Proof guide PDF](paper/guide.pdf)　·　[Source map](Loops/)　·　[Verification log](paper/verification.txt)　·　[Reproduce](#reproduce)

> **Local check passed**　Lean 4.24.0 · mathlib v4.24.0 · 44 modules · 45 axiom checks. Independent reproduction and human review are pending. [The counterexample in 001](https://github.com/spikeyang1030-maker/Coron-Conjecture) is outside this check.

## Which component contains the regular returns?

A **return** is an input that steers the equilibrium back to itself. It is **regular** if changing the input can move the endpoint in every direction to first order. Small-control local controllability already supplies arbitrarily small regular returns. The question is which connected component they occupy.

![Two schematic sets of return controls. A diamond may be close to the zero control yet in a different component.](paper/components.svg)

Each point represents a whole input. On the left, the regular returns shown lie in other components. On the right, one belongs to the component of zero. The criterion requires the right-hand property for **every** time and budget. The picture illustrates one test. The theorem assumes no path connectedness.

## Five ways to recognize continuous steering

Consider a control-affine system with locally C¹ coefficients near zero, a finite-dimensional real state space, a real Banach input space and a zero-input equilibrium at zero. Assume small-control two-point STLC. For every ε > 0, all sufficiently small ordered pairs of states can be joined in exactly ε units of time with essential control bound ε.

Fix any 1 ≤ p ≤ ∞. The budget is an open Lᵖ ball. Connectedness uses the **relative strong L¹ topology**. All conditions apply at every positive time. Local domains may depend on the time. See [the formal definitions](Loops/Statements.lean).

| Condition | Meaning |
| :--- | :--- |
| **A** · Null selection | An L¹-continuous choice sends nearby initial states to zero, uses zero control at zero and tends to zero in Lᵖ there. |
| **B** · Contraction | After any positive wait, the zero-padding map on sufficiently small loops contracts to zero within any prescribed loop budget, fixing zero. |
| **C** · Double time | After an equal wait, all sufficiently small loops lie in the zero component for any prescribed budget. |
| **D** · Regular return | For every budget the zero component contains a return at which the endpoint derivative in the input is onto. |
| **E** · Joint steering | A joint Lᵖ-continuous choice steers nearby endpoint pairs. It vanishes at the zero pair and is regular at every other pair. |

[**D implies E**](Loops/Theorem.lean#L72-L75) even without STLC. The construction uses [finite chains](Loops/Chain.lean) to obtain approximate paths inside the ambient control space. [Alternating corrections](Loops/Bridge.lean) restore the endpoints. [Radial gluing](Loops/Radial.lean) joins the choices as the endpoints approach zero. The theorem also gives equivalence with joint steering without the regularity clause.

## Reproduce

From a clean checkout on Linux with Python 3, Git and [elan](https://github.com/leanprover/elan) on PATH, allow access to the pinned dependencies and mathlib cache. Run at repository root.

```sh
sha256sum -c SHA256SUMS.txt
lake exe cache get
python3 -B verify.py
```

The expected status is `PASS 44 modules, 45 axiom checks` followed by source hashes. [verify.py](verify.py) rebuilds the project modules in a fresh output directory with warnings as errors. The [axiom audit](Loops.lean) permits only `propext`, `Classical.choice` and `Quot.sound`. The published run used an existing compiled mathlib cache. For interactive work use `lake build Loops`.

| Folder | Start here |
| :--- | :--- |
| [**Loops/**](Loops/) · Lean modules | [System](Loops/Cutoff.lean) · [STLC](Loops/LocalSTLC.lean) · [Statements](Loops/Statements.lean) · [Main theorem](Loops/Theorem.lean) |
| [**paper/**](paper/) · Documents | [Guide](paper/guide.pdf) · [LaTeX](paper/guide.tex) · [Log](paper/verification.txt) · [Schematic](paper/components.svg) |

The Lake entry point, toolchain, dependency lock and verifier remain at the root. [v1](https://github.com/spikeyang1030-maker/Loop-Connectivity/releases/tag/v1) preserves the original files and checksums.

## 中文

**回路连通性等价定理。** 在上述小控制局部可控等假设下，连续选择归零控制且在原点取零，等价于对每个正时长和正预算，零控制所在的连通分支内都有正则回路。每个指数 p 分别讨论，控制大小按 Lᵖ 约束，连通性按强 L¹ 相对拓扑判断，归零控制在原点还要按 Lᵖ 趋零。

难处在于仅有连通性，未必有一条连接两点的连续道路。证明先用有限链做出近似路径，再交替修正终点，最终得到同时依赖起点和终点的连续选择。[中文图解](https://github.com/spikeyang1030-maker/MathDiscovery/tree/main/stories/01-control#中文) · [检查 Lean 代码](Loops/Theorem.lean)

## Credit and scope

[spikeyang1030-maker](https://github.com/spikeyang1030-maker) initiated and directed the research, asking for a general criterion beyond one example. ChatGPT and Codex developed the arguments, Lean code, checks and exposition. The initiator has not independently verified the mathematics. The formal definitions, their match to the intended problem and the prior literature remain open to review. No priority claim is made.
