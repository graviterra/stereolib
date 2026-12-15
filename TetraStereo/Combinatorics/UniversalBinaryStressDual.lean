import TetraStereo.Combinatorics.UniversalBinaryStressScore

/-!
# An exact three-number criterion for arbitrary incident lengths

A singular optimum can always be raised to a positive determinant
at arbitrarily small cost by increasing only the center multiplier.
For strict negativity no singular certificate is necessary.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def Pass (u v : V) (r a b c : ℝ) : Prop :=
  1 < a ∧ 0 < b ∧ 0 < c ∧ 0 < delta a b c ∧ score u v r a b c < 0

variable {u v i j k : V} {r a b c : ℝ}

theorem Pass.stable (h : Pass u v r a b c) : Stable u v r := by
  obtain ⟨ha,hb,hc,d,s⟩ := h
  obtain ⟨i,j,k,m,e⟩ := canonical u v r ha.le hb.le hc.le d
  rw [← e] at s
  have neg := neg_of_mul_neg_right s d.le
  intro x y z hx hy hz
  exact lt_of_le_of_lt ((majorize ha.le hb.le hc.le hx hy hz u v).trans
    (m.max d.le r x y z)) neg

theorem Pass.mono (h : Pass u v r a b c) {s : ℝ} (hs : 0 ≤ s) (sr : s ≤ r) :
    Pass u v s a b c := by
  obtain ⟨ha,hb,hc,d,n⟩ := h
  refine ⟨ha,hb,hc,d,lt_of_le_of_lt ?_ n⟩
  have ap : 0 < a := zero_lt_one.trans ha
  have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs sr 2)
    (show 0 ≤ delta a b c * (a+b+c) by positivity)
  unfold score
  linarith only [h']

private theorem strict_slopes (ha : 1 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (d : 0 ≤ delta a b c) : 0 < b ∧ 0 < c ∧ 0 < 4*b*c-1 := by
  have h : 0 < (a-1)*(4*b*c-1) := by
    unfold delta at d
    linarith only [d,hb,hc]
  have p := pos_of_mul_pos_right h (sub_nonneg.mpr ha)
  refine ⟨?_,?_,p⟩
  · exact lt_of_le_of_ne hb (fun e => by rw [← e] at p; norm_num at p)
  · exact lt_of_le_of_ne hc (fun e => by rw [← e] at p; norm_num at p)

theorem Certificate.strict (h : Certificate u v r i j k a b c) (hr : 0 < r)
    (neg : bend u v i j k < 0) : ∃ w, Pass u v r w b c := by
  have m := h.balance
  obtain ⟨bp,cp,p⟩ := strict_slopes m.ha m.hb m.hc h.cubic
  let t := -bend u v i j k / (2*r^2)
  have ht : 0 < t := div_pos (neg_pos.mpr neg) (by positivity)
  have e : t * (2*r^2) = -bend u v i j k := div_mul_cancel₀ _ (by positivity)
  have ap : 1 < a+t := by linarith only [m.ha,ht]
  have d : 0 < delta (a+t) b c := by
    rw [show delta (a+t) b c = delta a b c + t*(4*b*c-1) by unfold delta; ring]
    exact add_pos_of_nonneg_of_pos h.cubic (mul_pos ht p)
  obtain ⟨x,y,z,_,val⟩ := canonical u v r ap.le bp.le cp.le d
  refine ⟨a+t,ap,bp,cp,d,?_⟩
  have g : penalized u v x y z r (a+t) b c < 0 := by
    have e' := h.bound x y z
    unfold penalized at e' ⊢
    linarith only [e',e,neg,mul_nonneg ht.le (sq_nonneg ‖x‖)]
  rw [← val]
  exact mul_neg_of_pos_of_neg d g

private theorem positive_radius (hr : 0 ≤ r) (h : Stable u v r) :
    ∃ s, 0 < s ∧ r ≤ s ∧ Stable u v s := by
  rcases hr.eq_or_lt with z|pos
  · subst r
    have g := (negative_iff _ _).mpr ((stable_zero u v).mp h)
    let s := (‖u-v‖-‖u+v‖)/(2*rate)
    have e : s*(2*rate) = ‖u-v‖-‖u+v‖ :=
      div_mul_cancel₀ _ (mul_pos (by norm_num) rate_pos).ne'
    have p : 0 < s := div_pos (by linarith only [g]) (mul_pos (by norm_num) rate_pos)
    exact ⟨s,p,p.le,(cert_of_gap p.le (by linarith only [g,e])).stable⟩
  exact ⟨r,pos,le_rfl,h⟩

theorem stable_iff (hr : 0 ≤ r) :
    Stable u v r ↔ ∃ a b c : ℝ, Pass u v r a b c := by
  constructor
  · intro h
    obtain ⟨s,hs,rs,g⟩ := positive_radius hr h
    obtain ⟨_,_,_,_,_,_,w⟩ := certificate_exists u v hs
    obtain ⟨_,p⟩ := w.strict hs (w.stable_iff.mp g)
    exact ⟨_,_,_,p.mono hr rs⟩
  rintro ⟨_,_,_,h⟩
  exact h.stable

assert_kernel_only Pass.stable
assert_kernel_only Pass.mono
assert_kernel_only Certificate.strict
assert_kernel_only stable_iff
end
end TetraStereo.Combinatorics.Universal.Binary.Stress
