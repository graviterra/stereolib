import TetraStereo.Combinatorics.FourScan

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

abbrev Scalar (n : ℕ) := (ZMod n → Bool) → ℝ

def pooled (f : Scalar n) (w : ZMod n → Bool) (d : ZMod n) : ℝ :=
  ∑ a, (f (step a d w) + f (flip (step a d w)))

theorem expanded_pool (eq : scans k w = scans k v) (r : ZMod n)
    {f : Scalar n} (h : Expansion k f) :
    ∑ d, pooled f w (r*d) = ∑ d, pooled f v (r*d) := by
  induction h with
  | term c xs l =>
    have formula (u : ZMod n → Bool) :
        ∑ d, pooled (fun w => c * product xs w) u (r*d) =
        (c+c*(-1:ℝ)^xs.length) * scan (xs.map (· * r)) u := by
      rw [← scan_scale]
      have t (b : ZMod n → Bool) : product xs (flip b) = (-1:ℝ)^xs.length * product xs b :=
        prod_flip _ _
      simp only [pooled,t,mul_sum,add_mul,mul_assoc]
    rw [formula,formula]
    rcases Nat.even_or_odd xs.length with even|odd
    · have a : (xs.map (· * r)).length = xs.length := List.length_map _
      exact congrArg (_ * ·) (congrFun eq
        (⟨xs.map (· * r), by rwa [a], by rwa [a]⟩ : Offsets n k))
    rw [odd.neg_one_pow]; ring
  | @add f g _ _ a b =>
    have e (u : ZMod n → Bool) (d : ZMod n) :
        pooled (fun x => f x + g x) u d = pooled f u d + pooled g u d := by
      unfold pooled; rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => add_add_add_comm _ _ _ _
    simp only [e,sum_add_distrib,a,b]
  | @sub f g _ _ a b =>
    have e (u : ZMod n → Bool) (d : ZMod n) :
        pooled (fun x => f x - g x) u d = pooled f u d - pooled g u d := by
      unfold pooled; rw [← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
    simp only [e,sum_sub_distrib,a,b]

def generators (n : ℕ) [NeZero n] := univ.filter (fun d : ZMod n => d.val.Coprime n)

theorem mem_generators (d : ZMod n) :
    d ∈ generators n ↔ ∃ u : (ZMod n)ˣ, (u : ZMod n) = d := by
  rw [generators,mem_filter, and_iff_right (mem_univ _)]
  constructor
  · intro cop
    exact ⟨ZMod.unitOfCoprime _ cop, by simp⟩
  rintro ⟨u,rfl⟩
  rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact u.isUnit

theorem unit_pool (eq : scans k w = scans k v) {f : Scalar n} (h : Order raw k f) :
    ∑ d ∈ generators n, pooled f w d = ∑ d ∈ generators n, pooled f v d := by
  rw [← sub_eq_zero,← sum_sub_distrib]
  apply sieve
  intro r
  rw [sum_sub_distrib,expanded_pool eq r (expand h),sub_self]

theorem invariant_eq (eq : scans k w = scans k v) {f : Scalar n}
    (h : Order raw k f) (s : Stable f) : f w = f v := by
  have sum (x : ZMod n → Bool) :
      ∑ d ∈ generators n, pooled f x d = (generators n).card * (n:ℝ) * 2 * f x := by
    have eq' : ∑ d ∈ generators n, pooled f x d =
        ∑ _d ∈ generators n, ∑ _a : ZMod n, (f x + f x) := by
      refine sum_congr rfl fun d hd => ?_
      obtain ⟨u,rfl⟩ := (mem_generators d).mp hd
      simp only [pooled,s.blind,s.affine]
    rw [eq']
    simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    ring
  have pos : 0 < (generators n).card :=
    card_pos.mpr ⟨1,(mem_generators _).mpr ⟨1,rfl⟩⟩
  have t := unit_pool eq h
  rw [sum,sum] at t
  exact mul_left_cancel₀ (by have := NeZero.pos n; positivity) t

theorem equivalence : scans k w = scans k v ↔
    ∀ f : Scalar n, Order raw k f → Stable f → f w = f v := by
  refine ⟨fun a _ b c => invariant_eq a b c,fun h => ?_⟩
  funext xs
  exact h _ ((scan_order xs.val).raise xs.property.1) (scan_stable _ xs.property.2)

assert_kernel_only equivalence
assert_kernel_only unit_pool

end
end TetraStereo.Four
