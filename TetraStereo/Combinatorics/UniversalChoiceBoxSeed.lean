import TetraStereo.Combinatorics.UniversalChoiceBox
import TetraStereo.Combinatorics.HexagonRuntimeMeter

/-!
# Seed radius by rational doubling

The eager arithmetic RAM computes both the initial bracket and its
binary exponent in one pass over coefficients and one loop of doubling.
Ceiling and logarithm occur only in the specification and termination
proof. The cost counts fixed-size local arithmetic and control steps.
-/
namespace TetraStereo.Combinatorics.Universal.Choice
open Cell
open HexagonCage.Runtime

def massM : List ℚ → Meter ℚ
  | [] => unitOp 1
  | a::q => (massM q).localOp fun m => |a| + |a⁻¹| + m

@[simp] theorem massM_out (q : List ℚ) : (massM q).out = mass q := by
  induction q <;> simp_all only [massM,Meter.localOp,unitOp,mass]

theorem massM_steps (q : List ℚ) : (massM q).steps = q.length + 1 := by
  induction q <;> simp_all only [massM,Meter.localOp,unitOp,List.length_nil,List.length_cons]

private theorem radius_iff (q : List ℚ) (j : ℕ) :
    (mass q)^2 + 1 ≤ (2:ℚ)^j ↔ exponent q ≤ j := by
  have positive : 0 < mass q := zero_lt_one.trans_le (mass_one q)
  have nz : ⌈mass q ^ 2⌉₊ ≠ 0 := (Nat.ceil_pos.mpr (pow_pos positive 2)).ne'
  rw [exponent,Nat.succ_le_iff,Nat.log2_lt nz]
  obtain ⟨t,h⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero j (by decide : (2:ℕ) ≠ 0))
  have hh : (2:ℚ)^j = (t:ℚ) + 1 := by exact_mod_cast h
  rw [h,hh,Nat.lt_succ_iff,Nat.ceil_le,add_le_add_iff_right]

def growM (q : List ℚ) (m : ℚ) (hm : m = mass q) (j : ℕ) (r : ℚ)
    (hr : r = 2^j) : Meter (ℕ × Bracket) :=
  if hit : m^2 + 1 ≤ r then unitOp (j,(-r,r))
  else
    let z := growM q m hm (j+1) (r*2) (by rw [hr,pow_succ])
    ⟨z.out,z.steps + 1⟩
termination_by exponent q - j
decreasing_by
  rw [hm,hr,radius_iff] at hit
  omega

theorem growM_eq (q : List ℚ) (m : ℚ) (hm : m = mass q) (j : ℕ) (r : ℚ)
    (hr : r = 2^j) (le : j ≤ exponent q) :
    growM q m hm j r hr = ⟨(exponent q,bracket q), exponent q - j + 1⟩ := by
  rw [growM]
  split
  next h =>
    rw [hm,hr,radius_iff] at h
    rw [hr,le_antisymm le h,Nat.sub_self]
    rfl
  next h =>
    rw [hm,hr,radius_iff] at h
    rw [growM_eq q m hm (j+1) (r*2) _ (by omega)]
    simp only [show exponent q - (j+1) + 1 = exponent q - j by omega]
termination_by exponent q - j
decreasing_by
  rename_i h
  rw [hm,hr,radius_iff] at h
  omega

def seedM (q : List ℚ) : Meter (ℕ × Bracket) :=
  let m := massM q
  let s := growM q m.out (massM_out q) 0 1 (pow_zero _).symm
  ⟨s.out,m.steps + s.steps + 1⟩

def seedCost (q : List ℚ) := q.length + 1 + (exponent q + 1) + 1

@[simp] theorem seedM_out (q : List ℚ) :
    (seedM q).out = (exponent q,bracket q) := by
  simp only [seedM,growM_eq q _ _ 0 _ _ (Nat.zero_le _)]

theorem seedM_steps (q : List ℚ) :
    (seedM q).steps = seedCost q := by
  simp only [seedM,growM_eq q _ _ 0 _ _ (Nat.zero_le _),massM_steps,Nat.sub_zero,seedCost]

assert_kernel_only seedM_out
assert_kernel_only seedM_steps

end TetraStereo.Combinatorics.Universal.Choice
