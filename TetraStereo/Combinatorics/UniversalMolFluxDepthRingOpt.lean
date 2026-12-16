import TetraStereo.Combinatorics.UniversalMolFluxDepthRing

/-!
# A ring profile using exactly 2n − 2 depth levels

Each rail starts with heights 0, 1, 0, ascends by units to 2n − 3,
then takes one step down and one back up. The two turns reuse levels
of the ascending stretch. Both rails use the same sequence.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring

private def rankAt (n i : ℕ) : ℕ :=
  if i < 2 then i else if i < 2*n then i - 2 else i - 4

noncomputable def best (n : ℕ) : Profile := fun i _ => rankAt n i

theorem best_joins (n : ℕ) : joins n (best n) := ⟨rfl,rfl⟩

variable {n : ℕ}

theorem best_units (hn : 3 ≤ n) : units n (best n) := by
  intro i hi b
  unfold top at hi
  have step : rankAt n (i+1) = rankAt n i + 1 ∨ rankAt n i = rankAt n (i+1) + 1 := by
    unfold rankAt
    split_ifs <;> omega
  rcases step with e|e <;> simp [best,e]

private theorem steady (i : ℕ) (lo : 2 ≤ i) (hi : i ≤ 2*n-2) :
    best n (i+1) false - best n i false = 1 := by
  have step : rankAt n (i+1) = rankAt n i + 1 := by
    unfold rankAt
    split_ifs <;> omega
  simp [best,step]

theorem best_steady (hn : 3 ≤ n) :
    ∀ i : ℕ, 2 ≤ i → i ≤ 2*n-2 →
      best n (i+1) false - best n i false = best n 3 false - best n 2 false := by
  have middle : 2 ≤ 2*n-2 := by omega
  intro i lo hi
  exact (steady i lo hi).trans (steady 2 le_rfl middle).symm

theorem best_levels (hn : 3 ≤ n) :
    levels n (best n) = (Finset.range (2*n-2)).image (fun i : ℕ => (i : ℝ)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨⟨i,b⟩,hi,rfl⟩ := Finset.mem_image.mp hx
    have lt : i < 2*n+1+1 := Finset.mem_range.mp (Finset.mem_product.mp hi).1
    refine Finset.mem_image.mpr ⟨rankAt n i,Finset.mem_range.mpr ?_,rfl⟩
    unfold rankAt
    split_ifs <;> omega
  intro hx
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have lt := Finset.mem_range.mp hi
  refine Finset.mem_image.mpr ⟨(i+2,false),Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (show i+2 < 2*n+1+1 by omega),Finset.mem_univ _⟩,?_⟩
  have eq : rankAt n (i+2) = i := by unfold rankAt; split_ifs <;> omega
  exact congrArg Nat.cast eq

theorem best_card (hn : 3 ≤ n) : (levels n (best n)).card = 2*n-2 := by
  rw [best_levels hn,Finset.card_image_of_injective _ Nat.cast_injective,Finset.card_range]

assert_kernel_only best_joins
assert_kernel_only best_units
assert_kernel_only best_steady
assert_kernel_only best_levels
assert_kernel_only best_card

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring
