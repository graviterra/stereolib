import TetraStereo.Combinatorics.UniversalMolClarSixDoubleFamily

/-! # Transferring flexible menus to rank-one measurements
-/
namespace TetraStereo.Clar.Six.Double
open Finset Curve Frame Eight Master
open scoped ComplexConjugate
open scoped Classical
noncomputable section


variable {r n : ℕ} {S : Finset ℂ}

theorem cardinality (h : Above S) :
    Fintype.card (↑(anchors n ∪ S) : Type) = 2*n+1+S.card := by
  rw [Fintype.card_coe,card_union_of_disjoint (anchor_disjoint h),anchor_count]

theorem transfer (h : Above S) (f : Flexible n S) : HasMoments (n+1) (2*n+1+S.card) := by
  let A := anchors n ∪ S
  have p : Fintype.card A = 2*n+1+S.card := cardinality h
  let e := (Fintype.equivFinOfCardEq p).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro x y b
  have u (z : ℂ) (a : z ∈ A) : Complex.normSq (innerValue (moment (n+1) z) x) =
      Complex.normSq (innerValue (moment (n+1) z) y) := by
    simpa using b (e.symm ⟨z,a⟩)
  exact Eight.moments f (fun j => u _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j))))
    fun _ a => u _ (mem_union_right _ a)

theorem moments (p : 2 ≤ alpha r) : HasMoments (4*r+4) (4*(4*r+4)-7) := by
  obtain ⟨S,e,h,f⟩ := family p
  have v := transfer h f
  rw [show 2*(4*r+3)+1+S.card = 4*(4*r+4)-7 by omega] at v
  exact v

theorem rank_one (p : 2 ≤ alpha r) : RankOne (4*r+4) (4*(4*r+4)-7) := by
  obtain ⟨Z,_,t⟩ := moments p
  exact ⟨fun i => moment (4*r+4) (Z i),t⟩

theorem sixteen : HasMoments 16 57 := moments (r := 3) (by decide)
theorem twenty_four : HasMoments 24 89 := moments (r := 5) (by decide)
theorem twenty_eight : HasMoments 28 105 := moments (r := 6) (by decide)

assert_kernel_only moments
assert_kernel_only rank_one
assert_kernel_only sixteen
end
end TetraStereo.Clar.Six.Double
