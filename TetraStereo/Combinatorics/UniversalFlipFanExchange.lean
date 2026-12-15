import TetraStereo.Combinatorics.UniversalFlipFanPassage

/-!
# The same two injective poses with opposite answers

The finite codes in the tie replay are realized by actual labeled
poses, both at the same strict interior tip height. An exchange is
possible under the distance constraints alone. It becomes impossible
when the labels have to remain distinct along the whole motion.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip

private theorem tie_pose (b : Bool → Bool) (inj : Function.Injective b) :
    ∃ p, Model 1 3 (fun _ : Bool => (2:ℝ)) p ∧ Function.Injective p ∧
      ∀ j, Signed (strictCode (b j)) (orient (p ∘ cell j)) := by
  have sep : Separates (fun _ : Bool => (2:ℝ)) b := fun _ _ ne _ => mt (@inj _ _) ne
  obtain ⟨p,ip,h⟩ := marked_distinct (s := 1) (by norm_num)
    (fun _ => by norm_num) (fun _ => by norm_num) (fun _ _ _ _ => by norm_num) sep
  refine ⟨p,⟨1,by norm_num [Set.mem_Icc],fun j => (h j).1⟩,ip,fun j => ?_⟩
  have nz := mt (((h j).1).flat_iff (by norm_num) (by norm_num)).mp (by norm_num : (1:ℝ) ≠ 4-2)
  have g := (h j).2
  cases e : b j <;> simp only [e,Bool.false_eq_true,↓reduceIte] at g
  · have neg := lt_of_le_of_ne g nz
    norm_num [strictCode,Signed,neg,neg.not_gt]
  · have pos := lt_of_le_of_ne g (Ne.symm nz)
    norm_num [strictCode,Signed,pos,pos.not_gt]

theorem exchange :
    let k := fun _ : Bool => (2:ℝ)
    ∃ p q, Model 1 3 k p ∧ Model 1 3 k q ∧ Function.Injective p ∧ Function.Injective q ∧
      (∀ j, Signed (strictCode j) (orient (p ∘ cell j))) ∧
      (∀ j, Signed (-strictCode j) (orient (q ∘ cell j))) ∧
      JoinedIn {z | Model 1 3 k z} p q ∧
      ¬ JoinedIn {z | Model 1 3 k z ∧ Function.Injective z} p q := by
  obtain ⟨p,hp,ip,a⟩ := tie_pose id Function.injective_id
  obtain ⟨q,hq,iq,b⟩ := tie_pose (!·) (by decide)
  have opp : ∀ j, Signed (-strictCode j) (orient (q ∘ cell j)) := by
    intro j
    rw [show -strictCode j = strictCode (!j) by cases j <;> norm_num [strictCode]]
    exact b j
  refine ⟨p,q,hp,hq,ip,iq,a,opp,?_,?_⟩
  · exact (family_motion (by norm_num) (fun _ => by norm_num) hp hq).mpr
      (fun _ _ => ⟨by norm_num [Set.mem_Icc],fun _ => le_rfl⟩)
  intro path
  have positive : 0 < orient (p ∘ cell true) := (a true).2.mp (by norm_num [strictCode])
  have negative : orient (q ∘ cell true) < 0 := (opp true).1.mp (by norm_num [strictCode])
  have sole := ((injective_motion (by norm_num) (fun _ => by norm_num) hp hq ip iq).mp
    path true (mul_neg_of_pos_of_neg positive negative)).2
  exact lt_irrefl _ (sole false (by decide))

assert_kernel_only exchange
end TetraStereo.Combinatorics.Universal.Flip.Fan
