import TetraStereo.Combinatorics.UniversalMolClarSixDoubleFirst

/-! # The second displacement covers the remaining cases
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {m n : ℕ} {a : Bool} {T D : Finset ℂ} {x y : ℂ} {d : ℝ}

theorem remaining {A U : Finset ℂ} {i j l h : Bool} (e : n = D.card+2)
    (s : A ⊆ D) (t : U ⊆ T) (r : ¬firstStage T U i)
    (c : n+T.card ≤ A.card+U.card+i.toNat+j.toNat+l.toNat+h.toNat) :
    (T.card = U.card+1 ∧ i = false ∧ j = true) ∨
    (T.card = U.card+2 ∧ i = true ∧ j = true ∧ l = true ∧ h = true) := by
  have v := card_le_card s
  have w : U.card < T.card :=
    lt_of_not_ge fun p => r (Or.inl (eq_of_subset_of_card_le t p))
  have b : T.card = U.card+1 → i = false := by
    intro u
    cases i
    · rfl
    exact (r (Or.inr ⟨u,rfl⟩)).elim
  cases i <;> cases j <;> cases l <;> cases h <;>
    simp at b c ⊢ <;> omega

theorem stage_two (w : Supply m T d) (b : n ≤ 2*m+1) (z : Line D)
    (e : n = D.card+2) (q : a = true → 2*m ≤ T.card+2)
    (v : Fresh T x) (t : ‖x‖ < d) (u : Fresh (insert x T) y) (k : ‖y⁻¹‖ < d)
    (p : Stage n a D T (firstStage T) (root x) (root y)) :
    Stage n a D T allCases (root x) (root y) := by
  intro A U i j l h _ c
  by_cases r : firstStage T U.val i
  · exact p A U i j l h r c
  have av := mem_powerset.mp A.property
  have tv := mem_powerset.mp U.property
  have g := line_subset z av
  have o : Above U.val := fun _ m => w.above _ (tv m)
  rcases remaining e av tv r c with ⟨f,rfl,rfl⟩|⟨f,rfl,rfl,rfl,rfl⟩
  · have f' := w.single u.drop (Or.inr k) tv f
    have a' := insert_above u.above o
    have s : list A.val U.val false true (root x) (root y) =
        A.val ∪ (insert y U.val).image root := by rw [image_insert,union_insert];rfl
    rw [s]
    simp only [Bool.toNat_true,Bool.toNat_false] at c
    exact fold g (by omega) a' f' ((degree_le _ _ _ _).trans b)
  have f' := w.pair v u t k tv f q
  have a' := insert_above u.above (insert_above v.above o)
  have s : list A.val U.val true true (root x) (root y) =
      A.val ∪ (insert y (insert x U.val)).image root := by
    rw [image_insert,image_insert,union_insert,union_insert,insert_comm]
    rfl
  rw [s]
  simp only [Bool.toNat_true] at c
  refine fold g (by simp;omega) a' f' ?_
  cases a <;> simp [degreeAt] <;> omega

assert_kernel_only stage_two
end
end TetraStereo.Clar.Six.Double
