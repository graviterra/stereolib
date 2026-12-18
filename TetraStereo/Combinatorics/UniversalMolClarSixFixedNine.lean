import TetraStereo.Combinatorics.UniversalMolClarSixFixedSetting
import TetraStereo.Combinatorics.UniversalMolClarSixProfile

/-! # Exact supplementary count at the single X pair

After Z and all the XXZZ moments at R12 and R19, exactly nine
more scalars are needed. They suffice at weight six at the same
pair. The lower bound allows arbitrary adaptive linear tests,
even given all three-site reductions as well.
-/
namespace TetraStereo.Clar.Patch50.FixedPair
open Six Quantum Cell Parity
open scoped Classical
noncomputable section

def lastNine (i : Fin 9) := extraWord ⟨30+i.val,by omega⟩

theorem nine_weight (i : Fin 9) : weight (lastNine i) = 6 := by
  rw [lastNine,extra_weight,if_neg]
  dsimp
  omega

theorem adequate {r s : ℕ} {A : Ens Space r} {B : Ens Space s}
    (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (cal : Calibrated A B)
    (hit : ∀ i, read A (matrix (lastNine i)) = read B (matrix (lastNine i))) :
    Products A B := by
  apply (extra_iff ha hb).mpr
  refine ⟨z,fun j => ?_⟩
  by_cases k : j.val < 30
  · obtain ⟨nd,a,b,len⟩ := spectator_spec j
    rw [if_pos k] at len
    obtain ⟨x,y,e⟩ := List.length_eq_two.mp len
    rw [e] at nd a b
    rw [extraWord,e]
    exact cal x y ⟨nd,a,b⟩
  let i : Fin 9 := ⟨j.val-30,by omega⟩
  have eq : lastNine i = extraWord j := by
    unfold lastNine
    congr 1
    exact Fin.ext (Nat.add_sub_of_le (by omega))
  rw [←eq]
  exact hit i

theorem lower_at {T : Type*} [Fintype T] {f : T → Reading} (ok : Resolves (Known center) f) :
    9 ≤ Fintype.card T := by
  simpa [Wide,Branch] using Cell.lower hidden_inj keep ok

theorem adaptive_at {P : Plan Reading} (ok : Distinguishes (Known center) P) :
    9 ≤ (Plan.visited (answers center) P).card := by
  simpa [Wide,Branch] using adaptive hidden_inj keep ok

assert_kernel_only nine_weight
assert_kernel_only adequate
assert_kernel_only lower_at
assert_kernel_only adaptive_at
end
end TetraStereo.Clar.Patch50.FixedPair
