import TetraStereo.Combinatorics.UniversalMolClarSixHybridTable

/-! # Verification of the additional forests and combined integer matrix -/
namespace TetraStereo.Clar.Patch50.Hybrid
open Six Packed
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000

theorem other_sites : AtPair otherX 5 14 := by intro i; simp [otherX]

theorem other_two : zeros otherX = 2 := by decide +kernel

theorem other_spec : ∀ i, (otherZ i).Nodup ∧ (Sum.inr 5 : Sites Idx) ∉ otherZ i ∧
    (Sum.inr 14 : Sites Idx) ∉ otherZ i ∧ (otherZ i).length = 2 := by
  simp only [←List.mem_toFinset]
  decide +kernel

theorem revised_ok : ∀ j, verifyPair G otherX otherZ (revised j) = true := by
  decide +kernel

theorem scale_ok : ∀ j, (revised j).count = (witnesses j).count ∨
    ∀ i : Fin 3, difference (revised j) i.val = 0 := by decide +kernel

theorem merged_ok : ∀ i j : Fin 39, difference (merged j) i.val =
    Sum.elim (fun k : Fin 39 => difference (witnesses j) k.val)
      (fun k : Fin 3 => difference (revised j) k.val) (key i) := by decide +kernel

theorem width_ok : ∀ i, Sum.elim (fun k : Fin 39 => if k.val < 30 then 4 else 6)
    (fun _ : Fin 3 => 4) (key i) = if i.val < 33 then 4 else 6 := by decide +kernel

theorem inverse_ok : ∀ j, verifyInverse merged (inverse j) j = true := by decide +kernel

theorem other_row (i : Fin 3) (j : Fin 39) :
    testRow otherX (otherZ i) (trade j).contrast =
      gain j * (difference (revised j) i.val : ℂ) := by
  have d : Describes (revised j) (trade j) := trade_matches j
  rw [(d.certify other_two (revised_ok j)).2.2 i,gain]
  rcases scale_ok j with e|e
  · rw [e]
  rw [e,Int.cast_zero,mul_zero,mul_zero]

assert_kernel_only other_row
assert_kernel_only merged_ok
assert_kernel_only inverse_ok
end
end TetraStereo.Clar.Patch50.Hybrid
