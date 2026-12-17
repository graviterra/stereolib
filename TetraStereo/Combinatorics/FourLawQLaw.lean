import TetraStereo.Combinatorics.FourLawQMissing

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Select
variable {n : ℕ} [NeZero n] {x y : ZMod n → Bool}

omit [NeZero n] in
theorem target_value (a d : Dir n) :
    target (Additive.ofMul a) (Additive.ofMul d) =
    ((if d = a then (1:ℝ) else 0) + (if d = -a then 1 else 0) : ℝ) := by
  have e : rev n + Additive.ofMul a = Additive.ofMul (-a) := by
    change Additive.ofMul ((-1:Dir n) * a) = _
    rw [neg_one_mul]
  simp [target,e];split_ifs <;> simp

theorem target_iff (hn : 3 ≤ n) : Selectable x ↔ ∃ a : Dir n, Built x (target (Additive.ofMul a)) := by
  constructor
  · rintro ⟨c,b,a,d,h⟩
    obtain rfl : d = -a := pin hn h (reflect_selector _ _ _ _)
    refine ⟨a,c,fun j => b j,fun i => ?_⟩
    have e := congrArg Complex.ofReal (h.2 i.toMul).symm
    rw [← target_value] at e
    simpa [selector,profile] using e
  rintro ⟨a,h⟩
  obtain ⟨c,b,eq⟩ := real_form h
  refine ⟨c,b,a,-a,(opposite hn a).symm,fun i => ?_⟩
  rw [eq,target_value,Complex.ofReal_re]

/-- All lengths, including the degenerate cases with only one unit. -/
theorem obstruction (x : ZMod n → Bool) :
    ¬ Selectable x ↔ n ≤ 2 ∨ ∃ s, Blind x s := by
  by_cases small : n ≤ 2
  · refine iff_of_true ?_ (.inl small)
    rintro ⟨_,_,a,b,h⟩
    have z : Fintype.card (Dir n) ≤ 1 := by
      rw [ZMod.card_units_eq_totient]
      have pos := NeZero.pos n
      interval_cases n <;> decide
    exact h.1 (Fintype.card_le_one_iff.mp z a b)
  rw [target_iff (by omega),or_iff_right small]
  constructor
  · intro no
    by_contra! none
    apply no
    refine ⟨1,(synthesis _).mpr (fun s hs hj => ?_)⟩
    rw [target_amplitude]
    rcases reversal s with h|h
    · exact False.elim (none s ⟨hs,h,hj⟩)
    rw [h,add_neg_cancel,zero_mul]
  rintro ⟨s,hs,he,hj⟩ ⟨a,ha⟩
  have e := (synthesis _).mp ha s hs hj
  rw [target_amplitude,he] at e
  exact mul_ne_zero (by norm_num) (clean _ _) e

theorem no_missing (hn : 3 ≤ n) : Selectable x ↔ ∀ s, ¬ Blind x s := by
  have t := obstruction x
  rw [or_iff_right (by omega : ¬ n ≤ 2)] at t
  exact (not_iff_not.mp (by simpa using t))

assert_kernel_only obstruction
#print axioms obstruction

end Select
end Spectral

end Law

end
end TetraStereo.Four
