# Loop connectivity and continuous steering

**MathDiscovery 002** · Nonlinear control · Lean 4.24.0 and mathlib v4.24.0 · Local check passed

[Theorem and proof guide](guide.pdf) · [Lean theorem](Loops/Theorem.lean) · [Definitions](Loops/Statements.lean) · [Verification log](verification.txt) · [Research index](https://github.com/spikeyang1030-maker/MathDiscovery)

For a control-affine system, a return control starts at the equilibrium and ends there. The issue is whether arbitrarily small **regular** returns can be found **in the connected component of zero**. Regularity means the derivative of the endpoint with respect to the control is onto.

The theorem uses a finite-dimensional real state space, a real Banach input space, locally C¹ coefficients and an equilibrium at zero. Small-control STLC means that for every ε > 0 every ordered pair of sufficiently small states can be joined in exactly ε units of time with essential control bound ε. Fix any exponent 1 ≤ p ≤ ∞. The budget uses the Lᵖ norm. Connectivity always uses the **relative strong L¹ topology**.

## Five equivalent conditions

Each property is required for every positive duration. Radii may depend on that duration. See [the precise quantifiers](Loops/Statements.lean).

| Lean name | Meaning |
| --- | --- |
| `A_null` | An L¹-continuous local null selection takes zero to zero and tends to zero in Lᵖ at the origin. |
| `B` | After any positive waiting time, the zero-padding map on small loops contracts to zero within a prescribed loop budget, fixing zero. |
| `C` | After doubling the duration by waiting, all sufficiently small loops lie in the zero component for a prescribed budget. |
| `D` | For every positive budget the zero component contains a regular return. |
| `E` | A joint local steering map is Lᵖ-continuous in both endpoints, vanishes at the zero pair and is regular at every other pair. |

[Local.five](Loops/Theorem.lean) also proves equivalence with joint steering without the regularity clause. **D implies E even without STLC.** STLC alone gives arbitrarily small regular returns, with no component specified. Each exponent is treated separately.

## Check the proof

Use a clean checkout on Linux with Git, Python 3, and [elan](https://github.com/leanprover/elan) on PATH. Allow network access for Lean, the pinned dependencies and the mathlib cache. Run from the repository root.

```sh
sha256sum -c SHA256SUMS.txt
lake exe cache get
python3 -B verify.py
```

The expected final status line before the source hashes is `PASS 44 modules, 45 axiom checks`. The script builds every project module in a fresh temporary directory, treats warnings as errors and limits the printed axiom dependencies to `propext`, `Classical.choice` and `Quot.sound`. For normal interactive use, run `lake build Loops`.

The published [local log](verification.txt) used an existing compiled mathlib cache. Its 47 file hashes cover the 44 Lean modules, the verifier, the Lake configuration and the toolchain file. The [release file manifest](SHA256SUMS.txt) also covers the dependency lockfile and documentation. The log records a local run, with independent reproduction pending.

## How to audit the result

1. Read the system, normalized integral trajectories and two-point STLC in [Cutoff.lean](Loops/Cutoff.lean). Check [LocalSTLC.lean](Loops/LocalSTLC.lean) and [Statements.lean](Loops/Statements.lean) against the intended control problem.
2. Check `Loops.PathSpace.Local.endpoint_near`, `regularReturn`, `D_to_E` and `five` in [Theorem.lean](Loops/Theorem.lean). The abstract flow assumptions are discharged in the local theorem.
3. Follow the [proof guide](guide.pdf) and [source](guide.tex). For the main constructive step, see [Chain](Loops/Chain.lean), [Chart](Loops/Chart.lean), [Bridge](Loops/Bridge.lean), [Radial](Loops/Radial.lean) and [Steering](Loops/Steering.lean).
4. Inspect [Loops.lean](Loops.lean) for the assertions audited by [verify.py](verify.py). To rebuild the guide with Tectonic, run `SOURCE_DATE_EPOCH=1797120000 tectonic guide.tex`.

## Contributions and limits

[spikeyang1030-maker](https://github.com/spikeyang1030-maker) initiated and directed the project, asking for a general criterion beyond a single counterexample. ChatGPT and Codex developed the arguments, formalization, verification script and exposition. The initiator has not independently verified the mathematics. The fit between the formal definitions and the intended problem, the exposition and the prior literature remain open to independent review.

Lean checks the formal statements in this project. **The polynomial example in project 001 and its periodic feedback claim are outside this verification.** No claim of first discovery or external certification is made.

## 中文说明

回路是从平衡点出发又回到平衡点的控制。关键在于任意小的预算内，零控制所在的连通分支能否容纳正则回路。控制大小按 Lᵖ 约束，连通性按强 L¹ 相对拓扑判断。每个指数分别讨论。

项目发起人负责选题和指导。AI 完成主要数学推导、Lean 形式化与文稿。已在本地完成核验，尚待独立复现和人工审阅。核验范围仅限本仓库形式化的命题，不含十二维反例及反馈结论。
