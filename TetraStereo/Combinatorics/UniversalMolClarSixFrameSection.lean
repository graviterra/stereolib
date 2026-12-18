import TetraStereo.Combinatorics.UniversalMolClarSixFrameCost

/-! # Generic secants exclude all planes below the dimension bound
-/
namespace TetraStereo.Clar.Six.Frame
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {J : Type*} [Fintype J] {Z : J → ℂ}
  {P Q : ℂ[X]} {n i j : ℕ} {S : Finset ℂ}

theorem General.count (g : General Z) (h : Pins P Q i j)
    (p : P.natDegree ≤ n) (q : Q.natDegree ≤ n) (u : i ≤ n) (v : j ≤ n)
    (s : ∀ l, secant P Q (Z l) (conj (Z l)) = 0) :
    Fintype.card J ≤ 2*n-2 := by
  choose w e using fun l => h.free.dependence (s l)
  let T := slots n i j P Q ∪ univ.image w
  have a (l : J) : Over T (Z l) ∧ Over T (conj (Z l)) :=
    e l T (mem_union_right _ (mem_image_of_mem _ (mem_univ l)))
      (h.coefficients p q subset_union_left)
  have b : (univ.image (digits Z)).card ≤ T.card := by
    refine over_card g.ind fun z m => ?_
    obtain ⟨⟨l,k⟩,_,rfl⟩ := mem_image.mp m
    obtain ⟨r,t⟩ := coordinate_over (a l).1 (a l).2
    cases k
    · exact r
    exact t
  have d : T.card ≤ 2*n-2 + Fintype.card J :=
    (card_union_le _ _).trans (Nat.add_le_add (h.slots_bound u v)
      (card_image_le.trans (card_univ.trans_le le_rfl)))
  rw [card_image_of_injective _ g.inj,card_univ,Fintype.card_prod,Fintype.card_bool] at b
  omega

def EmptySection (n : ℕ) (S : Finset ℂ) :=
  ∀ P Q : ℂ[X], P.natDegree ≤ n → Q.natDegree ≤ n → Free P Q → ¬Silent P Q S

theorem General.exclude (g : General Z) (h : S ⊆ univ.image Z)
    (a : 2*n ≤ S.card+1) : EmptySection n S := by
  intro P Q p q f s
  have m := f.positive p q
  obtain ⟨i,j,e⟩ := f
  obtain ⟨u,v⟩ := index_bound p q e
  have b := (g.subset h).count (adjust_pins e) (adjust_degree p q) (adjust_degree q p) u v
    (fun l => adjust_silent s _ _ _ _ l.property)
  rw [Fintype.card_coe] at b
  omega

assert_kernel_only General.exclude
end
end TetraStereo.Clar.Six.Frame
