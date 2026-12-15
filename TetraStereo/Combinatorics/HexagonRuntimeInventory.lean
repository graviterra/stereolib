import TetraStereo.Combinatorics.HexagonRuntimePolynomial
import TetraStereo.Combinatorics.HexagonRuntimeTrie

/-!
# Reading all labelled orbits without another exponential factor

The inventory is evaluated on a supplied traversal. Both senses are
checked and every accepted sense produces at most one label. The
right-to-left trie removes duplicate labels in the same order as the
original inventory, with one lookup and insertion per emitted label.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime

variable {I : Type} [Fintype I] [DecidableEq I]
  (G : I → I → Prop) [DecidableRel G] (t : Plan I) (hands : List (Hand I))

def readM (rs : List (Ring I)) (q : I → P) (b : Bool) :=
  (emit rs (fun r => unitOp (readBoat q r))).localOp (fun ys => (ys,readSenseQ t q b))

def labelsM (rs : List (Ring I)) (w : Word I) :=
  (placeM t (lookupM w)).next fun q =>
  (select [false,true] (fun b => validM G hands b q)).next fun bs =>
  emit bs (readM t rs q)

def rawM :=
  (ringsM t).next fun rs =>
  (wordsM G rs).next fun ws =>
  concatMap ws (labelsM G t hands rs)

def inventoryM := (rawM G t hands).next distinctM

theorem inventoryM_out : (inventoryM G t hands).out = inventory G t hands := by
  simp only [inventoryM,Meter.next,distinctM_out,rawM,ringsM_out,concatMap,labelsM,placeM_out,
    lookupM,select,validM_out,emit,readM,Meter.localOp,unitOp,inventory,← wordsM_out,
    List.flatMap_map]
  rfl

def labelsCost (n h r : ℕ) :=
  placeCost n r (lookupCost r) +
    (loop 2 (validCost n h) + loop 2 (loop r 1 + 1) + 1) + 1

def rawWork (n h r W : ℕ) :=
  ringCost r + (wordCost n r W + loop W (labelsCost n h r + 2) + 1) + 1

def inventoryWork (n h r W : ℕ) := rawWork n h r W + (2 + (W*2)*(r+4)) + 1

theorem labelsM_length (w : Word I) :
    (labelsM G t hands t.rings w).out.length ≤ 2 := by
  simp only [labelsM,Meter.next,emit,select,List.length_map]
  exact List.length_filter_le _ _

theorem labelsM_size (w : Word I) :
    ∀ x ∈ (labelsM G t hands t.rings w).out, x.1.length ≤ t.rings.length := by
  simp only [labelsM,Meter.next,emit,select,readM,Meter.localOp,List.mem_map]
  rintro _ ⟨_,_,rfl⟩
  simp only [List.length_map,le_refl]

theorem labelsM_bound {w : Word I} (hw : w.length = t.rings.length) :
    (labelsM G t hands t.rings w).steps ≤
      labelsCost (Fintype.card I) hands.length t.rings.length := by
  simp only [labelsM,Meter.next,placeM_cost (lookupM_steps w),hw,emit,select,validM_steps,
    readM,Meter.localOp,unitOp,cells_const,labelsCost]
  have h : ([false,true] : List Bool).length = 2 := rfl
  rw [h]
  gcongr
  exact List.length_filter_le _ _

theorem rawM_length : (rawM G t hands).out.length ≤ (2 ^ free G t.rings)*2 := by
  simp only [rawM,Meter.next,ringsM_out,concatMap]
  apply concat_length (wordsM_length G t.rings).le
  exact labelsM_length G t hands

theorem rawM_size : ∀ x ∈ (rawM G t hands).out, x.1.length ≤ t.rings.length := by
  simp only [rawM,Meter.next,ringsM_out,concatMap,List.mem_flatMap]
  rintro x ⟨w,_,h⟩
  exact labelsM_size G t hands w x h

theorem rawM_bound :
    (rawM G t hands).steps ≤
      rawWork (Fintype.card I) hands.length t.rings.length (2^free G t.rings) := by
  simp only [rawM,Meter.next,ringsM_out,rawWork]
  apply Nat.add_le_add_right
  apply Nat.add_le_add (ringsM_bound t)
  apply Nat.add_le_add_right
  apply Nat.add_le_add (wordsM_bound _ _ le_rfl)
  apply cells_le (wordsM_length G t.rings).le
  intro w hw
  exact Nat.add_le_add (labelsM_bound G t hands (word_size _ _ w hw)) (labelsM_length _ _ _ _)

theorem inventoryM_bound :
    (inventoryM G t hands).steps ≤
      inventoryWork (Fintype.card I) hands.length t.rings.length (2^free G t.rings) := by
  apply Nat.add_le_add_right
  apply Nat.add_le_add (rawM_bound G t hands)
  exact (distinctM_bound _ (rawM_size G t hands)).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (rawM_length G t hands)) _)

theorem inventoryWork_affine (n h r W : ℕ) :
    inventoryWork n h r W = bareWork n h r 0 + 3 + W * (7*r + labelsCost n h r + 11) := by
  unfold inventoryWork rawWork bareWork wordCost branchCost loop
  ring

theorem inventoryWork_mono {n h r s W : ℕ} (he : r ≤ s) :
    inventoryWork n h r W ≤ inventoryWork n h s W := by
  unfold inventoryWork rawWork ringCost wordCost labelsCost placeCost lookupCost
  gcongr

theorem inventoryM_auto {atoms : List I} (h : findCover G atoms = some t) :
    let n := Fintype.card I
    (inventoryM G t hands).steps ≤ overhead n hands.length + 3 +
      2^(free G t.rings) * (7*(n+2) + labelsCost n hands.length (n+2) + 11) := by
  have hh := (inventoryM_bound G t hands).trans (inventoryWork_mono (rings_bound G atoms h))
  rw [inventoryWork_affine] at hh
  exact hh

theorem inventory_polynomial (n h : ℕ) :
    7*(n+2) + labelsCost n h (n+2) + 11 =
      4*h + 4*n^4 + 8*n^3 + 20*n^2 + 44*n + 82 := by
  simp only [labelsCost,placeCost,lookupCost,validCost,loop]
  ring

assert_kernel_only inventory_polynomial
assert_kernel_only inventoryM_out
assert_kernel_only rawM_length
assert_kernel_only inventoryM_bound
assert_kernel_only inventoryWork_affine
assert_kernel_only inventoryM_auto

end TetraStereo.Combinatorics.HexagonCage.Runtime
