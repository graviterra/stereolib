import TetraStereo.Combinatorics.UniversalRingFlexSquare

/-! # The rotation that need never be tested

In the dihedral group on nine sites six addresses identify every subgroup
even though a four-step rotation is absent among the pair differences.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Flex.Square
open DihedralGroup Finset

theorem nine_optimal :
    Separates (sample 9 3 3) ∧ (sample 9 3 3).card = 6 ∧
    ∀ T : Finset (DihedralGroup 9), Separates T → 6 ≤ T.card :=
  optimal (p := 3) (by decide) 1

private def addr (b : Bool) (i : Fin 3) : DihedralGroup 9 :=
  if b then r (-(i.val : ZMod 9)) else sr ((3 * i.val : ℕ) : ZMod 9)

private theorem address {a : DihedralGroup 9} (h : a ∈ sample 9 3 3) :
    ∃ b i, a = addr b i := by
  rcases mem_union.mp h with u|v
  · obtain ⟨i,ok,rfl⟩ := mem_image.mp u
    exact ⟨true,⟨i,mem_range.mp ok⟩,rfl⟩
  obtain ⟨i,ok,rfl⟩ := mem_image.mp v
  exact ⟨false,⟨i,mem_range.mp ok⟩,rfl⟩

theorem four_missing (a b : DihedralGroup 9) (ha : a ∈ sample 9 3 3)
    (hb : b ∈ sample 9 3 3) : a*b⁻¹ ≠ r 4 := by
  have test : ∀ (u v : Bool) (i j : Fin 3), addr u i * (addr v j)⁻¹ ≠ r 4 := by decide
  obtain ⟨u,i,rfl⟩ := address ha
  obtain ⟨v,j,rfl⟩ := address hb
  exact test u v i j

theorem four_inferred (H : Subgroup (DihedralGroup 9)) :
    r 4 ∈ H ↔ r 0 * (r (-1))⁻¹ ∈ H := by
  rw [inv_r,neg_neg,r_mul_r,zero_add]
  constructor
  · intro h
    have e : (r 4 : DihedralGroup 9)^7 = r 1 := by rw [r_pow]; decide
    exact e ▸ H.pow_mem h 7
  intro h
  have e : (r 1 : DihedralGroup 9)^4 = r 4 := by rw [r_pow]; decide
  exact e ▸ H.pow_mem h 4

assert_kernel_only nine_optimal
assert_kernel_only four_missing
assert_kernel_only four_inferred
end TetraStereo.Combinatorics.RingBoundary.Flex.Square
