import TetraStereo.Combinatorics.UniversalMolClarSixRankTernary

/-! # Every nondegenerate Boolean parallelogram projects onto a square
-/
namespace TetraStereo.Clar.Six.Rank
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {H : Type*} [Fintype H]

theorem flat : ∀ a b c d : Bool, a ≠ b →
    a.toNat + d.toNat = b.toNat + c.toNat → a = c ∧ b = d := by decide

theorem line (w : Bool → Bool → Curve.Word H)
    (a : code (w false false) ≠ code (w true false))
    (e : code (w false false) + code (w true true) =
      code (w true false) + code (w false true)) :
    ∃ j : H, ∃ f : Bool → Bool, ∀ x y, w (f x) y j = x := by
  obtain ⟨j,g⟩ := Function.ne_iff.mp (fun h => a (congrArg code h))
  obtain ⟨u,v⟩ := flat _ _ _ _ g (pair_digits e j)
  refine ⟨j,fun x => if w false false j = x then false else true,?_⟩
  intro x y
  dsimp only
  split
  · rename_i h
    cases y
    · exact h
    exact u.symm.trans h
  rename_i n
  have d : w true false j = x := by
    cases p : w false false j <;> cases q : w true false j <;> cases x <;>
      simp [p,q] at n g ⊢
  cases y
  · exact d
  exact v.symm.trans d

theorem square (b : Bool → Bool → ℕ)
    (u : ∀ x y, ∃ w : Curve.Word H, code w = b x y)
    (a : b false false ≠ b true false) (c : b false false ≠ b false true)
    (e : b false false + b true true = b true false + b false true) :
    ∃ j k : H, ∃ r : Bool → Bool → Curve.Word H,
      (∀ x y, ∃ s t, code (r x y) = b s t) ∧
      (∀ x y, r x y j = x) ∧ ∀ x y, r x y k = y := by
  choose w f using u
  obtain ⟨j,g,h⟩ := line w (by simpa [f] using a) (by simpa [f] using e)
  obtain ⟨k,l,m⟩ := line (fun x y => w y x)
    (by simpa [f] using c) (by simp only [f];rw [add_comm (b false true)];exact e)
  exact ⟨j,k,fun x y => w (g x) (l y),fun x y => ⟨_,_,f _ _⟩,fun x y => h x _,fun x y => m y _⟩

assert_kernel_only square
end
end TetraStereo.Clar.Six.Rank
