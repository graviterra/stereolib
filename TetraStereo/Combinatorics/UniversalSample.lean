import TetraStereo.Combinatorics.UniversalInfinity
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-!
# Finite sampling of sign conditions in one real variable

A nonzero covering polynomial vanishes at all roots of the nonzero
test polynomials. Their signs are constant between successive roots.
In each bounded interval Rolle's theorem supplies a derivative root.
For the unbounded intervals the joint signs at infinity are attained
by actual points. Zero test polynomials cause no exceptions.
-/

namespace TetraStereo.Combinatorics.Universal

open Polynomial Filter Set

theorem sign_on_gap (p f : ℝ[X])
    (h : p ≠ 0 → ∀ t, p.eval t = 0 → f.eval t = 0)
    {a b : ℝ} (gap : ∀ t ∈ uIcc a b, f.eval t ≠ 0) :
    sign (p.eval a) = sign (p.eval b) := by
  by_cases hp : p = 0
  · simp [hp]
  have h0 : (0:ℝ) ∉ uIcc (p.eval a) (p.eval b) := by
    intro he
    obtain ⟨t,ht,ht'⟩ := intermediate_value_uIcc (a:=a) (b:=b) p.continuousOn he
    exact gap t ht (h hp t ht')
  rw [mem_uIcc] at h0
  rcases lt_trichotomy (p.eval a) 0 with ha|ha|ha
  · have hb : p.eval b < 0 := lt_of_not_ge (fun he => h0 (.inl ⟨ha.le,he⟩))
    rw [sign_neg ha,sign_neg hb]
  · rcases le_total (p.eval b) 0 with hb|hb
    · exact (h0 (.inr ⟨hb,ha.ge⟩)).elim
    exact (h0 (.inl ⟨ha.le,hb⟩)).elim
  have hb : 0 < p.eval b := lt_of_not_ge (fun he => h0 (.inr ⟨he,ha.le⟩))
  rw [sign_pos ha,sign_pos hb]

theorem signs_at_infinity (ps : List (ℝ[X] × ℤ)) (b : Bool) :
    ∃ x, ∀ p ∈ ps, sign (p.1.eval x) = infinitySign p.1 b := by
  have joint (l : Filter ℝ)
      (h : ∀ q : ℝ[X], ∀ᶠ x in l, sign (q.eval x) = infinitySign q b) :
      ∀ᶠ x in l, ∀ p ∈ ps, sign (p.1.eval x) = infinitySign p.1 b := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      filter_upwards [h p.1,ih] with x hp hx
      exact List.forall_mem_cons.mpr ⟨hp,hx⟩
  cases b
  · exact (joint atBot eventually_left).exists
  · exact (joint atTop eventually_right).exists

theorem critical_sample (f : ℝ[X]) (hf : f ≠ 0) (x : ℝ) (hx : f.eval x ≠ 0)
    (hl : ∃ a, a < x ∧ f.eval a = 0) (hr : ∃ b, x < b ∧ f.eval b = 0) :
    ∃ y ∈ (derivative f).roots.toFinset, ∀ t ∈ uIcc x y, f.eval t ≠ 0 := by
  let L := f.roots.toFinset.filter (· < x)
  let R := f.roots.toFinset.filter (x < ·)
  have memL (a) : a ∈ L ↔ f.eval a = 0 ∧ a < x := by
    unfold L
    rw [Finset.mem_filter,Multiset.mem_toFinset,mem_roots hf,IsRoot]
  have memR (b) : b ∈ R ↔ f.eval b = 0 ∧ x < b := by
    unfold R
    rw [Finset.mem_filter,Multiset.mem_toFinset,mem_roots hf,IsRoot]
  obtain ⟨a',ha',fa'⟩ := hl
  obtain ⟨b',hb',fb'⟩ := hr
  have hL : L.Nonempty := ⟨a',(memL _).mpr ⟨fa',ha'⟩⟩
  have hR : R.Nonempty := ⟨b',(memR _).mpr ⟨fb',hb'⟩⟩
  let a := L.max' hL
  let b := R.min' hR
  obtain ⟨fa,ha⟩ := (memL a).mp (L.max'_mem hL)
  obtain ⟨fb,hb⟩ := (memR b).mp (R.min'_mem hR)
  have hd : derivative f ≠ 0 := by
    intro e
    have hc := eq_C_of_derivative_eq_zero e
    have hh : f.eval x = f.eval a := by
      conv_lhs => rw [hc,eval_C]
      conv_rhs => rw [hc,eval_C]
    exact hx (hh.trans fa)
  obtain ⟨y,hy,fy⟩ := exists_deriv_eq_zero (ha.trans hb) f.continuousOn (fa.trans fb.symm)
  refine ⟨y,?_,?_⟩
  · rwa [Multiset.mem_toFinset,mem_roots hd,IsRoot,← f.deriv]
  · intro t ht ht'
    have hin : a < t ∧ t < b := by
      rcases mem_uIcc.mp ht with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
      · exact ⟨ha.trans_le h₁,h₂.trans_lt hy.2⟩
      exact ⟨hy.1.trans_le h₁,h₂.trans_lt hb⟩
    rcases lt_trichotomy t x with ht|rfl|ht
    · exact (not_le_of_gt hin.1) (L.le_max' t ((memL _).mpr ⟨ht',ht⟩))
    · exact hx ht'
    exact (not_le_of_gt hin.2) (R.min'_le t ((memR _).mpr ⟨ht',ht⟩))

theorem sample_iff (ps : List (ℝ[X] × ℤ)) (f : ℝ[X]) (hf : f ≠ 0)
    (hall : ∀ p ∈ ps, p.1 ≠ 0 → ∀ x, p.1.eval x = 0 → f.eval x = 0) :
    (∃ x, ∀ p ∈ ps, sign (p.1.eval x) = p.2) ↔
      (∀ p ∈ ps, infinitySign p.1 false = p.2) ∨
      (∀ p ∈ ps, infinitySign p.1 true = p.2) ∨
      (∃ x ∈ f.roots.toFinset, ∀ p ∈ ps, sign (p.1.eval x) = p.2) ∨
      (∃ x ∈ (derivative f).roots.toFinset, ∀ p ∈ ps, sign (p.1.eval x) = p.2) := by
  constructor
  · rintro ⟨x,hx⟩
    by_cases h : f.eval x = 0
    · exact .inr (.inr (.inl ⟨x,by rwa [Multiset.mem_toFinset,mem_roots hf,IsRoot],hx⟩))
    by_cases hl : ∃ a, a < x ∧ f.eval a = 0
    · by_cases hr : ∃ b, x < b ∧ f.eval b = 0
      · obtain ⟨y,hy,gap⟩ := critical_sample f hf x h hl hr
        refine .inr (.inr (.inr ⟨y,hy,?_⟩))
        exact fun p hp => (sign_on_gap p.1 f (hall p hp) gap).symm.trans (hx p hp)
      refine .inr (.inl ?_)
      intro p hp
      obtain ⟨y,hy,hxy⟩ := ((eventually_right p.1).and (eventually_gt_atTop x)).exists
      have gap : ∀ t ∈ uIcc x y, f.eval t ≠ 0 := by
        rw [uIcc_of_le hxy.le]
        intro t ht ht'
        rcases ht.1.eq_or_lt with rfl|hlt
        · exact h ht'
        exact hr ⟨t,hlt,ht'⟩
      exact hy.symm.trans ((sign_on_gap p.1 f (hall p hp) gap).symm.trans (hx p hp))
    left
    intro p hp
    obtain ⟨y,hy,hyx⟩ := ((eventually_left p.1).and (eventually_lt_atBot x)).exists
    have gap : ∀ t ∈ uIcc y x, f.eval t ≠ 0 := by
      rw [uIcc_of_le hyx.le]
      intro t ht ht'
      rcases ht.2.eq_or_lt with rfl|hlt
      · exact h ht'
      exact hl ⟨t,hlt,ht'⟩
    exact hy.symm.trans ((sign_on_gap p.1 f (hall p hp) gap).trans (hx p hp))
  · rintro (hl|hr|⟨x,_,hx⟩|⟨x,_,hx⟩)
    · obtain ⟨x,hx⟩ := signs_at_infinity ps false
      exact ⟨x,fun p hp => (hx p hp).trans (hl p hp)⟩
    · obtain ⟨x,hx⟩ := signs_at_infinity ps true
      exact ⟨x,fun p hp => (hx p hp).trans (hr p hp)⟩
    · exact ⟨x,hx⟩
    · exact ⟨x,hx⟩

assert_kernel_only sign_on_gap
assert_kernel_only signs_at_infinity
assert_kernel_only critical_sample
assert_kernel_only sample_iff

end TetraStereo.Combinatorics.Universal
