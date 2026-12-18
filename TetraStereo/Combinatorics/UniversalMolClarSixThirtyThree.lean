import TetraStereo.Combinatorics.UniversalMolClarSixEven
import TetraStereo.Combinatorics.UniversalMolClarSixFixedThirty

/-! # Thirty-three moments determine every real-part reduction through five sites -/
namespace TetraStereo.Clar.Patch50.Hybrid
open Six Quantum Cell Quantum.Ranks
open scoped Classical
noncomputable section
variable {r s t : ℕ} {A : Ens Space r} {B : Ens Space s}

theorem parts_iff (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (four : 4 ≤ t) (five : t ≤ 5) :
    UpTo t (realPart A) (realPart B) ↔ Hits first33 A B := by
  rw [low_part_iff (invariant_of_drawn ha) (invariant_of_drawn hb) five]
  constructor
  · exact fun h i => h _ (panel_real _) ((first_weight i).le.trans four)
  exact fun h w a l => complete_head ha hb z h w a (l.trans five)

theorem reductions_iff (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (ra : RealDensity A) (rb : RealDensity B)
    (z : SameZ A B) (four : 4 ≤ t) (five : t ≤ 5) :
    UpTo t A B ↔ Hits first33 A B := by
  rw [←parts_iff ha hb z four five,up_to_iff,up_to_iff]
  simp only [Quantum.read,real_iff_part.mp ra,real_iff_part.mp rb]

theorem after_real_four (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (low : UpTo 4 (realPart A) (realPart B)) (hit : Hits lastSix A B) :
    Products A B := by
  have h := (parts_iff ha hb z (le_refl 4) (by decide)).mp low
  apply sufficient ha hb z
  intro i
  by_cases p : i.val < 33
  · exact h ⟨i.val,p⟩
  let k : Fin 6 := ⟨i.val - 33,by omega⟩
  have e : i = ⟨33+k.val,by omega⟩ := Fin.ext (by simp only [k];omega)
  rw [e]
  exact hit k

assert_kernel_only parts_iff
assert_kernel_only reductions_iff
assert_kernel_only after_real_four
end
end TetraStereo.Clar.Patch50.Hybrid
