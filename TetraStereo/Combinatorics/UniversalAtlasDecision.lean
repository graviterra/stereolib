import TetraStereo.Combinatorics.UniversalAtlasVerify

/-!
# Complete decision for a given table and verification for partial tables

A dense submission is compared entry by entry with its reconstruction.
For partial observations the caller supplies at most four rows. Every
supplied row is checked, even if no pivot selected it. In this meter a
lookup in a packet of at most four rows is a bounded template operation.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonCage.Runtime Universal.Flip.Fan

variable {I : Type}

def allOf (D : I → I → ℚ) : Observations I := fun i j => some (D i j)

theorem matches_all (D T : I → I → ℚ) : Matches (allOf D) T ↔ T = D := by
  constructor
  · exact fun h => funext fun i => funext fun j => h i j _ rfl
  rintro rfl i j _ h
  exact Option.some.inj h

variable {n : ℕ} (o : Fin n) (D : Fin n → Fin n → ℚ)
  (cs : List (Constraint (Fin n)))

def denseM := inspectM o (allOf D) D cs

theorem denseM_steps : (denseM o D cs).steps ≤ inspectCost n cs.length :=
  inspectM_steps _ _ _ _

theorem denseM_iff : (denseM o D cs).out = true ↔ Global (liftQ D) cs := by
  rw [denseM,inspectM_iff]
  simp only [matches_all]
  constructor
  · rintro ⟨e,g⟩
    rwa [e] at g
  intro g
  have pose : MetricPose (liftQ D) := by
    obtain ⟨p,h,inj,_⟩ := id g
    exact ⟨p,h,inj⟩
  have eq : rebuild (List.finRange n) o D = D := by
    apply liftQ_injective
    rw [rebuild_cast]
    exact ((metric_iff_rebuild List.mem_finRange o).mp pose).2
  exact ⟨eq,eq.symm ▸ g⟩

theorem denseM_local : (denseM o D cs).out = true ↔ AtMost (liftQ D) cs 8 :=
  (denseM_iff o D cs).trans (eight_iff List.mem_finRange)

variable (O : Observations (Fin n)) (w : Packet (Fin n) ℚ)

def rowsM (xs : List (Fin n)) :=
  forAll w.rows fun r => forAll xs fun i => unitOp (decide (r.2 i = D r.1 i))

theorem rowsM_iff :
    (rowsM D w (List.finRange n)).out = true ↔ w.Agrees D := by
  simp only [rowsM,Packet.Agrees,forAll,unitOp,List.all_eq_true,decide_eq_true_eq,
    List.mem_finRange,forall_const]

theorem rowsM_steps : (rowsM D w (List.finRange n)).steps ≤ 8*n+9 := by
  simp only [rowsM,forAll,unitOp,cells_const,loop,List.length_finRange]
  exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ w.size) 1).trans (by omega)

def packetM :=
  (tableM o w.input).next fun table =>
  (tipIndicesM n).next fun xs =>
    (rowsM (atPair table) w xs).and (verifyM xs O (atPair table) cs)

def packetCost (n m : ℕ) := 1710*n^2 + 206*n + 4*m + 32

theorem packetM_steps : (packetM o cs O w).steps ≤ packetCost n cs.length := by
  simp only [packetM,Meter.next,Meter.and,Meter.both,tipIndicesM_out,tipIndicesM_steps,
    verifyM_steps,List.length_finRange,packetCost,tableM_out]
  have t := tableM_steps o w.input
  have a := rowsM_steps (rebuild (List.finRange n) o w.input) w
  unfold tableCost at t
  omega

theorem packetM_iff : (packetM o cs O w).out = true ↔
    let T := rebuild (List.finRange n) o w.input
    w.Agrees T ∧ Matches O T ∧ Global (liftQ T) cs := by
  have test := inspectM_iff o O w.input cs
  simp only [inspectM,Meter.next,tipIndicesM_out,tableM_out] at test
  simp only [packetM,Meter.next,Meter.and,Meter.both,tipIndicesM_out,tableM_out,
    Bool.and_eq_true,rowsM_iff,test]

theorem rational_iff :
    (∃ w, (packetM o cs O w).out = true) ↔ ∃ T, Matches O T ∧ Global (liftQ T) cs := by
  constructor
  · rintro ⟨v,h⟩
    exact ⟨_,((packetM_iff o cs O v).mp h).2⟩
  rintro ⟨T,matchT,g⟩
  obtain ⟨p,d,inj,_⟩ := id g
  obtain ⟨v,agree,eq⟩ := compressQ List.mem_finRange o (B := T) ⟨p,d,inj⟩
  refine ⟨v,(packetM_iff o cs O v).mpr ?_⟩
  simp only [eq,agree,matchT,g,and_self]

assert_kernel_only denseM_steps
assert_kernel_only denseM_iff
assert_kernel_only denseM_local
assert_kernel_only rowsM_steps
assert_kernel_only packetM_steps
assert_kernel_only packetM_iff
assert_kernel_only rational_iff
end TetraStereo.Combinatorics.UniversalStereo.Atlas
