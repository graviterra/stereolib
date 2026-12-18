import TetraStereo.Combinatorics.UniversalMolClarSixSelectFanTensor

/-! # Antipodal colorings of a product of cube boundaries
-/
namespace TetraStereo.Clar.Six.Fan
open Finset Parity
open scoped Classical
noncomputable section

variable {J K I : Type*} [Fintype J] [Fintype K] {N : ℕ}
  {S : Finset J} {T : Finset K} {p : Node J} {q : Node K}
  {c : Paint (J ⊕ K) I} {A : List J} {B : List K}

abbrev left (J K : Type*) [Fintype J] : Finset (J ⊕ K) := univ.disjSum ∅

abbrev right (J K : Type*) [Fintype K] : Finset (J ⊕ K) := (∅ : Finset J).disjSum univ

def Guard (c : Paint (J ⊕ K) I) (N : ℕ) : Prop :=
  ∀ S p T q, Outer N S p → Outer N T q →
    Proper c (S.disjSum T) (Sum.elim p q) ∧
    Reverses c (left J K) (2*N) (S.disjSum T) (Sum.elim p q) ∧
    Reverses c (right J K) (2*N) (S.disjSum T) (Sum.elim p q)

omit [Fintype J] [Fintype K] in
theorem grid_product (a : Outer N S p) (b : Outer N T q) :
    InGrid (2*N) (S.disjSum T) (Sum.elim p q) := by
  rintro (i|i)
  · simpa using a.1 i
  simpa using b.1 i

omit [Fintype K] in
theorem mirror_left (N : ℕ) (S : Finset J) (p : Node J) (T : Finset K) (q : Node K) :
    mirror (left J K) (2*N) (S.disjSum T) (Sum.elim p q) = Sum.elim (reflect N S p) q := by
  funext i
  cases i <;> simp [mirror,left,reflect]

omit [Fintype J] in
theorem mirror_right (N : ℕ) (S : Finset J) (p : Node J) (T : Finset K) (q : Node K) :
    mirror (right J K) (2*N) (S.disjSum T) (Sum.elim p q) = Sum.elim p (reflect N T q) := by
  funext i
  cases i <;> simp [mirror,right,reflect]

variable [Fintype I]

theorem Guard.exchange_left (h : Guard c N) (m : 0 < N) (a : A.Nodup) (b : B.Nodup)
    (n : ℕ) :
    tensor (hemi N false A) (hemi N true B) (cut c true (W c n)) =
    tensor (hemi N true A) (hemi N true B) (cut c false (W c n)) := by
  rw [tensor_apply,tensor_apply]
  apply paired_outer m a
  intro S p r
  apply hemi_outer m b true
  intro T q s
  have g := h _ _ _ _ r s
  rw [← mirror_left]
  exact opposite g.1 (grid_product r s) g.2.1 n

theorem Guard.exchange_right (h : Guard c N) (m : 0 < N) (a : A.Nodup) (b : B.Nodup)
    (n : ℕ) :
    tensor (hemi N true A) (hemi N false B) (cut c true (W c n)) =
    tensor (hemi N true A) (hemi N true B) (cut c false (W c n)) := by
  rw [tensor_apply,tensor_apply]
  apply hemi_outer m a true
  intro S p r
  apply paired_outer m b
  intro T q s
  have g := h _ _ _ _ r s
  rw [← mirror_right]
  exact opposite g.1 (grid_product r s) g.2.2 n

assert_kernel_only Guard.exchange_left
assert_kernel_only Guard.exchange_right
end
end TetraStereo.Clar.Six.Fan
