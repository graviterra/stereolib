import TetraStereo.Combinatorics.UniversalMolClarPhysicalStandard
import TetraStereo.Combinatorics.UniversalMolClarPhysicalOptimal

/-! # Universal optimality on a single lost direction

The very same edge maximizes the difference between any two
normalized matching mixtures sharing their Z probabilities.
The sites of a rival test may lie on the same sublattice.
All spectator labels are allowed.
-/
namespace TetraStereo.Clar.Physical
open Quantum Product Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {E : I → I → Prop}
  {P Q R S : Drawing E} {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def contrast (A : Ens (Bits I) r) (B : Ens (Bits I) s) (M : Obs (Bits I)) :=
  read A M - read B M

theorem calibrate (loss : SingleLoss (duo P Q) (duo R S))
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (z : SameZ A B) :
    ∃ c : ℝ, ∀ M : Obs (Bits I), Refines M → contrast A B M =
      (c:ℂ) * contrast (vector (state P Q R S)) (vector (state R S P Q)) M := by
  have f : collision P Q R S := loss.same
  have g : collision R S P Q := Eq.symm f
  obtain ⟨c,d⟩ := relative_line loss ha ma hb mb z
    (drawn_state ..) f.unit (drawn_state ..) g.unit f.same (f.not_tables loss.ne)
  exact ⟨c,fun _ p => p.transfer d⟩

omit [Fintype I] in
theorem pair_real (i j : Sites I) (z : Bits I) {a b : Bra} (u : RealVec a) (t : RealVec b) :
    IsReal (pairBra i j z a b) := by
  intro k x
  rw [pairBra]
  split_ifs
  · exact u x
  · exact t x
  · exact real_bra _ _ x

theorem Ternary.scale {d x : ℂ} (h : Ternary d x) (c : ℂ) : Ternary (c*d) (c*x) := by
  rcases h with rfl|rfl|rfl <;> simp [Ternary]

variable {i j : I}

def reference (A : Ens (Bits I) r) (B : Ens (Bits I) s) (i j : I) :=
  contrast A B (edgeTest i j false true)

theorem calibrate_edge (f : collision P Q R S) (m : used P Q i j) (n : ¬used R S i j) :
    reference (vector (state P Q R S)) (vector (state R S P Q)) i j =
      1/2^(Fintype.card I+2) := by
  change probability P Q R S i j false true - probability R S P Q i j false true = _
  rw [f.contrast,if_pos m,if_neg n,sub_zero,mul_one]
  rfl

theorem all_atoms (loss : SingleLoss (duo P Q) (duo R S)) (m : used P Q i j) (n : ¬used R S i j)
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (z : SameZ A B)
    {a : Bits I} (small : flips a ≤ 2) (o : Bits I) :
    Ternary (reference A B i j) (gap A B a o) := by
  have f : collision P Q R S := loss.same
  obtain ⟨c,k⟩ := calibrate loss ha ma hb mb z
  change Ternary (contrast A B (edgeTest i j false true)) (contrast A B (effect (setting a o)))
  rw [k _ (refines_joint _ _),k (edgeTest i j false true) (refines_joint _ _)]
  exact (show Ternary (reference (vector (state P Q R S)) (vector (state R S P Q)) i j)
    (gap (vector (state P Q R S)) (vector (state R S P Q)) a o) from by
      rw [calibrate_edge f m n];exact f.atom small o).scale c

theorem all_pairs (loss : SingleLoss (duo P Q) (duo R S)) (m : used P Q i j) (n : ¬used R S i j)
    (ha : Support.Drawn E A) (ma : read A eye = 1)
    (hb : Support.Drawn E B) (mb : read B eye = 1) (z : SameZ A B)
    {u v : Sites I} (h : u ≠ v) (o : Bits I) {a b : Bra} (p : UnitBra a) (q : UnitBra b) :
    ‖contrast A B (effect (pairBra u v o a b))‖ ≤ ‖reference A B i j‖ := by
  have f : collision P Q R S := loss.same
  obtain ⟨c,k⟩ := calibrate loss ha ma hb mb z
  rw [reference,k _ (refines_product (pair_real u v o p.1 q.1)),k (edgeTest i j false true) (refines_joint _ _),
    norm_mul,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  change ‖pairGap (state P Q R S) (state R S P Q) u v o a b‖ ≤
    ‖reference (vector (state P Q R S)) (vector (state R S P Q)) i j‖
  rw [calibrate_edge f m n,power_norm]
  exact f.pair_bound h o p q

assert_kernel_only calibrate
assert_kernel_only calibrate_edge
assert_kernel_only all_atoms
assert_kernel_only all_pairs
end
end TetraStereo.Clar.Physical
