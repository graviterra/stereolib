import TetraStereo.Engine.RingDiolChoice

/-!
# Executable two-distance selection and readback

Enumerate the nineteen additional queries and each pair once, excluding
the two C–H bonds that are inputs already. Check the winning pair against
the universal geometric criterion. For any rational input with the fixed
heavy frame, two one-sided tests suffice for the actual R/S reader.
-/

set_option autoImplicit false
namespace TetraStereo.Engine.RingDiolPanel

open OneCenter RingDiolCrystal RingDiolRelative RingOrientationTransfer
open RingDiolChoice RingDiolChoice.Probe RingDiolContacts

def candidates : List Probe :=
  let is := List.finRange 10
  (is.erase 0).map atA ++ (is.erase 1).map atB ++ [betweenH]

def pairs : List Probe → List (Probe × Probe)
  | [] => []
  | i :: rest => rest.map (fun j => (i,j)) ++ pairs rest

def wins (p : Probe × Probe) : Bool :=
  decide ((p.1 = atA 4 ∧ p.2 = atB 8) ∨ (p.1 = atB 8 ∧ p.2 = atA 4))

theorem correct (p : Probe × Probe) : wins p = true ↔ Solves p.1 p.2 :=
  decide_eq_true_iff.trans (unique_pair _ _).symm

theorem result :
    candidates.Nodup ∧ candidates.length = 19 ∧
    (pairs candidates).length = 171 ∧
    (pairs candidates).filter wins = [(atA 4, atB 8)] := by
  decide +kernel

/-- The oriented heavy frame is fixed. Only upper bounds are required
on the two modeled C–H lengths. -/
theorem readback (s : SpatialConfiguration) (n : s.positions.length = 24)
    (heavy : ∀ i : Idx, i.val < 10 → placed s i = ref i)
    (ba : ‖placed s 12 - ref 0‖ ≤ ‖ref 12 - ref 0‖)
    (bb : ‖placed s 13 - ref 1‖ ≤ ‖ref 13 - ref 1‖)
    (a : ‖placed s 12 - ref 4‖ ≤ 2550000000)
    (b : 3120000000 ≤ ‖placed s 13 - ref 8‖) :
    hands s = (some .R, some .R) := by
  have t : 0 < vol (placed s) twist := by
    unfold vol twist
    simp only [heavy 4 (by decide), heavy 5 (by decide), heavy 3 (by decide), heavy 6 (by decide)]
    exact signs.2.2.1
  have x : vol (placed s) first < 0 := by
    unfold vol first
    simp only [heavy 8 (by decide), heavy 1 (by decide), heavy 7 (by decide)]
    exact first_contact _ ba a
  have y : vol (placed s) second < 0 := by
    unfold vol second
    simp only [heavy 9 (by decide), heavy 0 (by decide), heavy 2 (by decide)]
    exact second_contact _ bb b
  rw [decode_hands s n (mul_neg_of_neg_of_pos x t) (mul_neg_of_neg_of_pos y t)]
  rw [← qvol_cast] at t
  have bit : 0 < qvol s twist := by exact_mod_cast t
  simp [twistBit, bit]

assert_kernel_only correct
assert_kernel_only result
assert_kernel_only readback

end TetraStereo.Engine.RingDiolPanel
