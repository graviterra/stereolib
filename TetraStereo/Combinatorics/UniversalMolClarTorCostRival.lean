import TetraStereo.Combinatorics.UniversalMolClarTorCostVariance

/-! # Full physical competitors at the same off-axis budget

The matching support comes from the common Z setting. The X-pair
correlations enforce the missing zero-magnetization condition.
Thus no promise, even of total singlet spin, is needed for the rival.
-/
namespace TetraStereo.Clar.TorCost
open Finset Inertia Letter Quantum Torus
open scoped Classical ComplexConjugate
noncomputable section

variable {h i n t : ℕ} {r : Bool}

theorem z_only {A : Ens (Torus.State h) i} {B : Ens (Torus.State h) n} (d : AxisData r t A B) :
    SameZ A B := by
  apply z_iff.mpr
  intro w p
  apply d
  · intro _ j
    rcases p j with e|e <;> simp [e]
  · have z : other Z w = 0 := by
      apply card_eq_zero.mpr
      ext j
      rcases p j with e|e <;> simp [e]
    exact z.trans_le (Nat.zero_le _)

theorem x_only {A : Ens (Torus.State h) i} {B : Ens (Torus.State h) n}
    (ht : 2 ≤ t ∨ h = 0) (d : AxisData r t A B) (j k) :
    read A (matrix (xPair j k)) = read B (matrix (xPair j k)) := by
  apply d
  · intro _ l
    by_cases e : j = k
    · simp [xPair,e]
    simp only [xPair,if_neg e,both]
    split <;> decide
  · rcases ht with ht|ht
    · have w : Quantum.weight (xPair j k) ≤ 2 := by
        by_cases e : j = k
        · simp [xPair,e,Quantum.weight]
        rw [xPair,if_neg e]
        exact weight_both j k X
      have := split_weight (a := Z) (by decide) (xPair j k)
      omega
    · exact (all_flips _).trans (by simp [ht])

variable {A : Ens (Label h) i} {B : Ens (Torus.State h) n}

theorem confines (ht : 2 ≤ t ∨ h = 0) (d : AxisData r t (Torus.prepare A) B) :
    Torus.prepare (Torus.recover B) = B := by
  have z := z_only d
  apply prepare_recover _ z
  have p := (Support.drawn_test_x (interiorChart h)).mp (prepare_inside A)
  have b : Support.Drawn (inside h) B := (Support.drawn_test_x (interiorChart h)).mpr
    ⟨p.1.transport z,transfer_x (x_only ht d) p.2⟩
  exact b.singlet

theorem strict_pauli (ht : 2*h ≤ t) (d : AxisData false t (Torus.prepare A) B) :
    gram (Torus.prepare A) = gram B := by
  have e := confines (by omega) d
  have q : AxisData false t (Torus.prepare A) (Torus.prepare (Torus.recover B)) := e.symm ▸ d
  exact (prepare_faithful.mpr (pauli_upper ht q)).trans (congrArg gram e)

theorem strict_real (ht : 2*h ≤ t) (d : XData t (Torus.prepare A) B) :
    RealProducts (Torus.prepare A) B := by
  have e := confines (by omega) (x_iff.mp d)
  have q : XData t (Torus.prepare A) (Torus.prepare (Torus.recover B)) := e.symm ▸ d
  exact e ▸ real_upper ht q

assert_kernel_only confines
assert_kernel_only strict_pauli
assert_kernel_only strict_real
end
end TetraStereo.Clar.TorCost
