# The zero component of the return controls

**MathDiscovery 002** · A reading map for the Lean 4 proof

Fix a real finite-dimensional state space, a real Banach input space and a control-affine system with C¹ coefficients near an equilibrium at zero. Assume small-control two-point STLC in exact time. Fix an exponent 1 ≤ p ≤ ∞.

For each time T and each budget e, take the controls in the open Lᵖ ball of radius e that steer zero back to zero at time T. Give this set the strong L¹ subspace topology. A return is regular if the endpoint derivative in the control variable is onto.

The key equivalence in `Theorem.lean` is between the following properties.

- **Continuous null selection.** For each T > 0, controls steering nearby states to zero can be selected continuously in L¹. The selection is zero at the origin and tends to zero there in Lᵖ.
- **Regularity in the zero component.** For each T > 0 and each e > 0, the connected component containing the zero control contains a regular return.

The second property gives a continuous Lᵖ steering map for pairs of nearby endpoints even without STLC. The choice is zero at the zero pair and regular at other pairs. The connected component need not be assumed path connected. Finite chains give approximate paths, then endpoint corrections on alternating half intervals enforce exact steering.

## Source map

| Question | Files |
| --- | --- |
| What is a trajectory and what is STLC? | `Cutoff.lean`, `LocalSTLC.lean` |
| Which conditions are equivalent? | `Statements.lean`, `Theorem.lean` |
| Where does the rank increase? | `OpenRank.lean`, `Return.lean` |
| How does a continuous choice contract padded loops? | `Contraction.lean`, `Splicing.lean` |
| How does connectedness suffice? | `Chain.lean`, `Chart.lean`, `Bridge.lean` |
| How are the local choices joined at the origin? | `Link.lean`, `Radial.lean`, `Steering.lean` |

The entry point is `Loops.PathSpace.Local.five`. The local Lean check covers the formal theorem. The equivalence with the intended mathematical formulation still calls for independent human review. This project does not verify the polynomial example in MathDiscovery 001.

[spikeyang1030-maker](https://github.com/spikeyang1030-maker) initiated and guided the research. ChatGPT and Codex developed the mathematical arguments, Lean code and exposition.
