import TetraStereo.Combinatorics.UniversalMolClarPhysicalSpanning
import TetraStereo.Combinatorics.UniversalMolClarPhysicalMenu38

/-! # The 38-spin star centred at R3

Use the X pair R3,L4 and measure Z only at L5 and L0. For the
same-Z comparisons on this graph, the four-site outcome +,-,+,+
has exactly the contrast of the full R3+,L4- reference outcome
with all the other spins fixed to left one and right zero.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product Patch38
open scoped Classical ComplexConjugate
noncomputable section

theorem present38 : used p q 3 4 := by unfold used;decide +kernel
theorem absent38 : ¬used r s 3 4 := by unfold used;decide +kernel

theorem count38 : Star.count p.val q.val = 2 := spanning_count pq 0

theorem overlap38 : Star.overlap p.val q.val = 1/2^18 := by
  rw [spanning_overlap pq 0,Fintype.card_fin]
  norm_num

theorem after38 (t : ℕ) : After G.edge t ↔ 4 ≤ t := after_iff loss _

theorem sites38 :
    footprint r s 3 4 = quartet (.inr 3) (.inl 4) (.inl 5) (.inl 0) :=
  by rw [footprint,show r.val 3 = 5 by decide +kernel,show s.val 3 = 0 by decide +kernel]

def star38 := pulse (.inr (3:Idx)) (.inl 4) (.inl 5) (.inl 0)
def label38 : Bits Idx := fun k => decide (k = .inl 4)

theorem spokes38 : spokes r s 3 4 = star38 :=
  by rw [spokes,star38,show r.val 3 = 5 by decide +kernel,show s.val 3 = 0 by decide +kernel]

theorem signs38 : signs (footprint r s 3 4) label38 (footprint r s 3 4) = -1 := by
  simp [sites38,quartet,signs,phaseAt,label38,Inertia.sign]

theorem pulse38 :
    contrast ψ38 φ38 (matrix star38) = -(1/2^17) := by
  have e := pair38.star present38 absent38
  rw [spokes38,overlap38,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_pow,
    Complex.ofReal_ofNat] at e
  exact e.trans (by norm_num)

theorem variation38 : variation ψ38 φ38 (edgeAxes 3 4) = 1/2^18 :=
  (pair38.star_distance present38 absent38).trans overlap38

theorem sharp38 : Sharp ψ38 φ38 (.inr 3) (.inl 4) (1/2^18) := by
  refine ⟨.inl 5,.inl 0,by simp [outside],by simp [outside],by simp,
    pulse_weight (by simp) (by simp [outside]) (by simp [outside]) (by simp),?_⟩
  change ‖contrast ψ38 φ38 (matrix star38)‖ = _
  rw [pulse38,norm_neg,norm_div,norm_one,norm_pow,Complex.norm_ofNat]
  norm_num

theorem star38_repair (z : Bits Idx) : Supplement G.edge (fun _ : Unit => starEvent r s 3 4 z) :=
  star_repair loss present38 absent38 z

variable {a b} {A : Ens (Bits Idx) a} {B : Ens (Bits Idx) b}

theorem reduced38 (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1) (z : SameZ A B) :
    contrast A B (starEvent r s 3 4 label38) = reference A B 3 4 := by
  rw [star_outcome loss present38 absent38 ha ma hb mb z,signs38,count38]
  norm_num

theorem reduced_gap38 : contrast ψ38 φ38 (starEvent r s 3 4 label38) = 1/2^21 :=
  (reduced38 normalized38.1 normalized38.2.2.1 normalized38.2.1 normalized38.2.2.2.1
    normalized38.2.2.2.2.1).trans sign_change38.1

def fourMenu (z : Bits Idx) : Option (Fin 4837) → Obs (Bits Idx)
  | none => starEvent r s 3 4 z
  | some k => menu38 false true (some k)

theorem four_complete38 (z : Bits Idx) : Complete G.edge (fourMenu z) := by
  intro _ _ _ _ ha ma hb mb e
  exact star38_repair z _ _ _ _ ha ma hb mb
    (menu_z38 (x := false) (y := true) ha ma hb mb (fun k => e (some k))) (fun _ => e none)

assert_kernel_only count38
assert_kernel_only overlap38
assert_kernel_only after38
assert_kernel_only sites38
assert_kernel_only pulse38
assert_kernel_only variation38
assert_kernel_only sharp38
assert_kernel_only star38_repair
assert_kernel_only reduced38
assert_kernel_only reduced_gap38
assert_kernel_only four_complete38
end
end TetraStereo.Clar.Physical
