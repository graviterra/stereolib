import TetraStereo.Combinatorics.UniversalRecoverTraffic

/-! # Multiplicity of each displacement in a pooled count -/
namespace TetraStereo.Combinatorics.Universal.Recover.Intrinsic

open Finset
variable {n : ℕ} [NeZero n]

/-- Multiplication by g has precisely g preimages at multiples of g.
Writing q = n/g, the low digit modulo q is fixed and the high digit is free. -/
theorem fiber_multiple {g : ℕ} (gn : g ∣ n) (k : ZMod n) :
    (univ.filter (fun d : ZMod n => (g : ZMod n)*d = k)).card =
      if g ∣ k.val then g else 0 := by
  have gp := Nat.pos_of_dvd_of_pos gn (NeZero.pos n)
  let q := n/g
  have eq : g*q = n := Nat.mul_div_cancel' gn
  have val (d : ZMod n) : ((g : ZMod n)*d).val = g*(d.val % q) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val d,← Nat.cast_mul,ZMod.val_natCast]
    rw [← Nat.mul_mod_mul_left,eq]
  by_cases hk : g ∣ k.val
  · rw [if_pos hk]
    obtain ⟨r,hr⟩ := hk
    have rq : r < q := (Nat.mul_lt_mul_left gp).mp (by rw [eq,← hr]; exact k.val_lt)
    have qp : 0 < q := by omega
    have low (d : ZMod n) : (g : ZMod n)*d = k ↔ d.val % q = r := by
      rw [← (ZMod.val_injective n).eq_iff,val,hr,Nat.mul_right_inj gp.ne']
    conv_rhs => rw [← card_range g]
    refine card_bij (fun d _ => d.val / q) ?_ ?_ ?_
    · intro d _
      apply mem_range.mpr
      rw [Nat.div_lt_iff_lt_mul qp,eq]
      exact d.val_lt
    · intro a ha b hb high
      change a.val / q = b.val / q at high
      have ha' := (low a).mp (mem_filter.mp ha).2
      have hb' := (low b).mp (mem_filter.mp hb).2
      apply ZMod.val_injective n
      calc
        _ = q*(a.val/q) + a.val%q := (Nat.div_add_mod _ _).symm
        _ = b.val := by rw [high,ha',← hb',Nat.div_add_mod]
    intro j hj
    have lt : r+q*j < n := by
      have h := Nat.mul_le_mul_left q (show j+1 ≤ g from mem_range.mp hj)
      rw [Nat.mul_succ,Nat.mul_comm q g,eq] at h
      omega
    have v : ((r+q*j : ℕ) : ZMod n).val = r+q*j :=
      (ZMod.val_natCast _ _).trans (Nat.mod_eq_of_lt lt)
    refine ⟨↑(r+q*j),mem_filter.mpr ⟨mem_univ _,(low _).mpr ?_⟩,?_⟩
    · rw [v,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt rq]
    dsimp only
    rw [v,Nat.add_mul_div_left _ _ qp,Nat.div_eq_of_lt rq,zero_add]
  rw [if_neg hk,card_eq_zero,filter_eq_empty_iff]
  intro d _ e
  exact hk ⟨_,by rw [← e,val]⟩

theorem spread_multiple (w : ZMod n → Bool) {g : ℕ} (gn : g ∣ n) :
    spread w g = g * ∑ k : ZMod n, if g ∣ k.val then Defect.mismatch w k else 0 := by
  have sum : spread w g = ∑ d : ZMod n, Defect.mismatch w ((g : ZMod n)*d) := by
    unfold spread
    apply sum_congr rfl
    intro d _
    rw [Defect.mismatch,Defect.changes,← sum_filter,sum_const,smul_eq_mul,mul_one]
    apply congrArg Finset.card
    ext a
    simp only [mem_filter,mem_univ,true_and]
    exact ne_comm
  rw [sum,← Finset.sum_fiberwise' univ (fun d : ZMod n => (g : ZMod n)*d)
    (Defect.mismatch w),mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sum_const,smul_eq_mul,fiber_multiple gn]
  split <;> simp

assert_kernel_only fiber_multiple
assert_kernel_only spread_multiple
end TetraStereo.Combinatorics.Universal.Recover.Intrinsic
