import TetraStereo.Combinatorics.UniversalModeLiftGraph

/-! # The measured graph count equals the arithmetic count -/
namespace TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial

attribute [local irreducible] total degree edge graphCount edgeCount weight

/-- A mask stores one Boolean at each of the twelve cell origins. -/
private def Stores (m : Nat) (f : Nat → Bool) : Prop :=
  m < 4096 ∧ ∀ i, i < 12 → bit m i = f i

private theorem Stores.slide {m k : Nat} {f : Nat → Bool} (a : Stores m f) (h : k < 12) :
    Stores (turn m k) (fun i => f ((i+k)%12)) := by
  refine ⟨turn_bound _ _, fun i hi => ?_⟩
  rw [turn_bit a.1 h hi, a.2 _ (Nat.mod_lt _ (by decide))]

private theorem Stores.both {m n : Nat} {f g : Nat → Bool}
    (a : Stores m f) (b : Stores n g) :
    Stores (m &&& n) (fun i => f i && g i) := by
  refine ⟨andBound a.1, fun i hi => ?_⟩
  dsimp only
  rw [← a.2 i hi, ← b.2 i hi]
  exact Nat.testBit_and _ _ _

private theorem Stores.diff {m n : Nat} {f g : Nat → Bool}
    (a : Stores m f) (b : Stores n g) :
    Stores (m ^^^ n) (fun i => f i ^^ g i) := by
  refine ⟨xorBound a.1 b.1, fun i hi => ?_⟩
  dsimp only
  rw [← a.2 i hi, ← b.2 i hi]
  exact Nat.testBit_xor _ _ _

private theorem Stores.count {m : Nat} {f : Nat → Bool} (a : Stores m f) :
    weight m = total 12 (fun i => (f i).toNat) := by
  rw [pop_sum a.1]
  exact total_congr fun i hi => congrArg Bool.toNat (a.2 i hi)

private theorem common (x y z : Bool) : ((x ^^ y) ^^ (x ^^ z)) = (y ^^ z) := by
  cases x <;> cases y <;> cases z <;> decide

private theorem both_nat (x y : Bool) : (x && y).toNat = x.toNat * y.toNat := by
  cases x <;> cases y <;> decide

set_option maxHeartbeats 800000

/-- Read the proximity graph on all 216 measured points. The equality is for
the entire edge count, before extracting any bit. -/
theorem graph_count_eq {p : Frame} {w : Nat} (hw : w < 4096) (hp : FitsFrame w p) :
    graphCount p = edgeCount w := by
  let u := turn w 5
  let v := turn w 7
  let m := u ^^^ v
  let a := w ^^^ turn w 6
  let b := u ^^^ turn w 8
  let c := (w ^^^ u) &&& (w ^^^ v)
  have W : Stores w (bit w) := ⟨hw,fun _ _ => rfl⟩
  have U := W.slide (by decide : 5 < 12)
  have V := W.slide (by decide : 7 < 12)
  have M : Stores m (fun i => top (env w i)) := by
    refine ⟨(U.diff V).1, fun i hi => ?_⟩
    exact ((U.diff V).2 i hi).trans (common (bit w i) _ _).symm
  have A : Stores a (fun i => first (env w i)) := W.diff (W.slide (by decide : 6 < 12))
  have B : Stores b (fun i => second (env w i)) := by
    have e := U.diff (W.slide (by decide : 8 < 12))
    refine ⟨e.1,fun i hi => ?_⟩
    exact (e.2 i hi).trans (common (bit w i) _ _).symm
  have C : Stores c (fun i => thirdTag (env w i)) := (W.diff U).both (W.diff V)
  have size : 2*weight a + 2*weight b + weight c =
      total 12 (fun i => sizeAt (env w i)) := by
    rw [A.count,B.count,C.count,← total_mul,← total_mul,← total_add,← total_add]
    rfl
  have omitted :
      (2*weight (m &&& turn a 6) + 2*weight (m &&& turn b 6) + weight (m &&& turn c 6)) +
      (weight (m &&& turn a 5) + 2*weight (m &&& turn b 5) +
        weight (m &&& (w ^^^ u) &&& turn c 5)) +
      (weight (m &&& turn a 7) + weight (m &&& (w ^^^ v) &&& turn c 7)) =
        total 12 (loss w) := by
    have h5 : 5 < 12 := by decide
    have h6 : 6 < 12 := by decide
    have h7 : 7 < 12 := by decide
    rw [(M.both (A.slide h6)).count,(M.both (B.slide h6)).count,
        (M.both (C.slide h6)).count,(M.both (A.slide h5)).count,
        (M.both (B.slide h5)).count,((M.both (W.diff U)).both (C.slide h5)).count,
        (M.both (A.slide h7)).count,((M.both (W.diff V)).both (C.slide h7)).count]
    simp only [← total_mul,← total_add]
    apply total_congr
    intro i _
    simp only [loss,leftLoss,rightLoss,sizeAt,population,both_nat,env,delta]
    ring
  have z := graph_balance hp
  rw [← M.count,← size,← omitted] at z
  unfold edgeCount
  exact Nat.eq_sub_of_add_eq z

noncomputable def measuredBit (p : Frame) : Bool := (graphCount p / 2) % 2 == 1

theorem bit_from_atoms {p : Frame} {w : Nat} (hw : w < 4096) (hp : FitsFrame w p) :
    measuredBit p = edgeBit w := by
  rw [measuredBit,graph_count_eq hw hp,edgeBit]

/-- The six observed counts and one graph bit agree exactly when the underlying
words represent the same class. The two error fields may be unrelated. -/
theorem reconstruction {p q : Frame} {x y : Nat}
    (hx : x < 4096) (hy : y < 4096) (hp : FitsFrame x p) (hq : FitsFrame y q) :
    (measuredProfile p = measuredProfile q ∧ measuredBit p = measuredBit q) ↔
      canonical x = canonical y := by
  rw [profile_from_atoms hx hp,profile_from_atoms hy hq,bit_from_atoms hx hp,bit_from_atoms hy hq]
  exact edge_bit_resolves x y hx hy

assert_kernel_only graph_count_eq
assert_kernel_only bit_from_atoms
assert_kernel_only reconstruction

end TetraStereo.Combinatorics.Universal.Mode.Lift.Spatial
