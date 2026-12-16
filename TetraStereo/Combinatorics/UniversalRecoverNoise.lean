import TetraStereo.Combinatorics.UniversalRecoverMoments
import TetraStereo.Combinatorics.UniversalRecoverNumeric

/-! # Counting substitutions against the two classes of a candidate block -/
namespace TetraStereo.Combinatorics.Universal.Recover

namespace Intrinsic
open Finset
variable {n : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Defect
variable {p : ℕ} {x : ℕ → Bool}

def added (u w : ZMod n → Bool) (i : ZMod n) := !u i && w i
def kept (u w : ZMod n → Bool) (i : ZMod n) := u i && w i

theorem account (u w : ZMod n → Bool) :
    let loss := (univ.filter fun i => u i ≠ w i).card
    upCount u + upCount w = 2 * upCount (kept u w) + loss ∧
      2 * upCount (added u w) + upCount u = upCount w + loss := by
  let one (b : Bool) := if b = true then 1 else 0
  have a (i : ZMod n) : one (u i) + one (w i) =
      2*one (kept u w i) + (if u i ≠ w i then 1 else 0) := by
    cases h : u i <;> cases g : w i <;> simp [one,kept,h,g]
  have b (i : ZMod n) : 2*one (added u w i) + one (u i) =
      one (w i) + (if u i ≠ w i then 1 else 0) := by
    cases h : u i <;> cases g : w i <;> simp [one,added,h,g]
  have l := sum_congr (s₁ := univ) rfl (fun i _ => a i)
  have r := sum_congr (s₁ := univ) rfl (fun i _ => b i)
  simpa only [sum_add_distrib,← mul_sum,one,← card_filter,upCount] using And.intro l r

def ups (p : ℕ) (x : ℕ → Bool) := univ.filter (fun i : Fin p => x i.val = true)

theorem ups_card (p : ℕ) (x : ℕ → Bool) : (ups p x).card = weight p x := by
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr i.isLt,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ eq => Fin.ext eq
  intro i hi
  obtain ⟨lt,h⟩ := mem_filter.mp hi
  exact ⟨⟨i,mem_range.mp lt⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem overlap_sum (pn : p ∣ n) (hx : Word p x) (w : ZMod n → Bool) :
    ∑ i ∈ ups p x, counts w p i = upCount (kept (register n x) w) := by
  let r (j : ZMod n) : Fin p := ⟨j.val % p,Nat.mod_lt _ (Nat.pos_of_dvd_of_pos pn (NeZero.pos n))⟩
  let U := univ.filter fun j => w j = true
  have f (i : Fin p) : counts w p i = (U.filter fun j => r j = i).card := by
    simp only [U,filter_filter,counts,Fin.ext_iff,r]
  simp_rw [f]
  rw [sum_card_fiberwise_eq_card_filter]
  unfold upCount
  congr 1
  ext j
  simp only [U,mem_filter,mem_univ,true_and,ups,r,kept,register,Bool.and_eq_true]
  rw [← hx.1 j.val, and_comm]

theorem extra (u w : ZMod n → Bool) (i : Fin p) :
    counts w p i ≤ counts u p i + counts (added u w) p i := by
  unfold counts
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro j hj
  obtain ⟨a,b,c⟩ := mem_filter.mp hj
  cases h : u j
  · exact mem_union_right _ (mem_filter.mpr ⟨a,by simp [added,h,b],c⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨a,h,c⟩)

theorem constraints {w : ZMod 210 → Bool} (pn : p ∣ 210) (hx : Word p x)
    (loss : (univ.filter fun i => register 210 x i ≠ w i).card ≤ 29) :
    feasible p (weight p x) (upCount w) ∧
    upCount w + weight p x*(210/p) - 29 ≤ 2*(∑ i ∈ ups p x, counts w p i) ∧
    2*upCount (added (register 210 x) w) + weight p x*(210/p) ≤ upCount w + 29 := by
  have eq : upCount (register 210 x) = weight p x*(210/p) := by
    rw [upCount_register,mul_comm,← weight_repeat hx,Nat.div_mul_cancel pn]
  have h := account (register 210 x) w
  dsimp only at h
  rw [eq] at h
  have bound : upCount (kept (register 210 x) w) ≤ upCount (register 210 x) := by
    exact card_le_card (fun j hj => mem_filter.mpr ⟨mem_univ _,
      (Bool.and_eq_true_iff.mp (mem_filter.mp hj).2).1⟩)
  rw [eq] at bound
  rw [overlap_sum pn hx]
  unfold feasible
  omega

assert_kernel_only account
assert_kernel_only ups_card
assert_kernel_only overlap_sum
assert_kernel_only extra
assert_kernel_only constraints
end Intrinsic
end TetraStereo.Combinatorics.Universal.Recover
