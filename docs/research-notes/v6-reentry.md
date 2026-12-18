# When the singlet returns in a six-spin magnet

**Research preprint · 18 December 2026 · Proof guide**

[Read the manuscript](v6-reentry.pdf) · [Explore the zero-field diagram](https://www.graviterra.org/v6-reentry) · [Derivation and sources](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18) · [Download the study](https://raw.githubusercontent.com/graviterra/mathematics/main/preprints/v6-reentry/2026-12-18/reproduction.zip)

For two coupled triangles of spin ½ at zero field, set $x=J_1>0$, $y=J_2\ge0$, $z=J_3>0$. Increasing $z$ gives exclusive ground spins $0\to1\to0$ exactly when

$$
\frac12<\frac yx<\frac{5\sqrt{85}-23}{38}.
$$

The two singlets that meet the triplet have opposite permutation characters. Their own crossings have different consequences. One sits inside the triplet region. The other, beyond $z=x$, changes the ground state without changing its spin. For $y/x=0.55$ the two singlets cross near $z/x=0.330761$ and $1.679152$.

## Proof map

Start with [Results](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseResults.lean). It checks 36 selected declarations. The principal namespace is `TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase`.

| Question | Formal entry points |
|---|---|
| Does the reduction cover the full Hamiltonian? | [Diagram](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseDiagram.lean) and [Variational](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseVariational.lean) compare the four sectors and complex trial energies. |
| Can the field skip a spin? | [Law](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseLaw.lean) bounds adjacent gaps for nonnegative exchanges. |
| What forces reentry? | [Zero](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseZero.lean), [Threshold](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseThreshold.lean), [Reentry](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseReentry.lean) and [Window](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseWindow.lean) give the sign test, the unique switch in $y$, and both directions of the return criterion. |
| What happens at the maximum? | [Multiplicity](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseMultiplicity.lean) counts two independent singlets and three triplet projections. [Parity](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseParity.lean) distinguishes the singlets. [Seam](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseSeam.lean) finds the other two normalized five-state points with both spins present. |
| Which singlet wins? | [Return](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseReturn.lean) and [Sweep](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseSweep.lean) locate the hidden coincidence and the later ground switch, including ties. |
| Why is the lower endpoint excluded? | [Weak](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseWeak.lean) verifies polynomial cancellations. The analytic expansion is in the manuscript. |
| How can we test the published formula? | [Obstruction](../../TetraStereo/Combinatorics/UniversalMolResonancePhaseObstruction.lean) and [PanelB](../../TetraStereo/Combinatorics/UniversalMolResonancePhasePanelB.lean) test the expression in [Eq. (20) of arXiv:2011.12266v1](https://arxiv.org/pdf/2011.12266v1#page=4) and isolate a field at which the ordering reverses. |

## Reproduction

Run the [all-spin calculation](../../validation/check_v6_ground_phases.py) and [fixed-projection calculation](../../validation/check_v6_reentry_multiplicity.py) from this repository with NumPy and SymPy. The last command only checks the plan.

```sh
python3 -B validation/check_v6_ground_phases.py --polynomials --point 1 0.5 0.3 1.55
python3 -B validation/check_v6_reentry_multiplicity.py
python3 -B tools/build_lean_project_bounded.py --check \
  --module TetraStereo.Combinatorics.UniversalMolResonancePhaseResults
```

See the [verification guide](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/verification.md) for the bounded build, caches and target hashes. The [reentry review](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/reentry-precedent.md) and [multiplicity review](https://github.com/graviterra/mathematics/tree/main/preprints/v6-reentry/2026-12-18/multiplicity-precedent.md) identify antecedents. This result concerns a finite isotropic spin model. Application to a measured compound requires additional evidence.
