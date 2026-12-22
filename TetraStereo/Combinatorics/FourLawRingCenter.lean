import TetraStereo.Combinatorics.FourLawRingEquilateral
import TetraStereo.Combinatorics.FourLawSZCounts

/-! Replacing a reference word by its centred minority preserves
the nonzero channels individually. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool} {g : Steps p}

open Midpoint
variable {w : ZMod p → Bool}

theorem view_channel (vw : w ∈ views v) {k : ℕ} (s : AddChar (Steps p) ℂ)
    (i : Channel p k) : coeff (light k w) s i ≠ 0 ↔ coeff (light k v) s i ≠ 0 := by
  have tr (x : ZMod p → Bool) (a : ZMod p) (d : Dir p) :
      coeff (light k (step a d x)) s i = s (-(Additive.ofMul d)) * coeff (light k x) s i := by
    refine Eq.trans ?_ (coeff_translate (light k x) s i (Additive.ofMul d))
    refine sum_congr rfl fun t _ => ?_
    apply congrArg (s t * ·)
    change (feature (step a d x) t.toMul false i.val : ℂ) = (feature x (d*t.toMul).val false i.val : ℂ)
    rw [mul_comm]
    exact congrArg Complex.ofReal (shifted (t.toMul,false,i.val) x a d false)
  have fl (x : ZMod p → Bool) : coeff (light k (flip x)) s i =
      (-1:ℂ)^i.val.length * coeff (light k x) s i := by
    have l (d : Steps p) : light k (flip x) d i =
        (-1:ℂ)^i.val.length * light k x d i := by
      simp only [light,feature,trans,Complex.ofReal_sum,mul_sum]
      refine sum_congr rfl fun b _ => ?_
      have z := congrArg Complex.ofReal
        (prod_flip i.val (step b 1 (orient false (step 0 d.toMul.val x))))
      push_cast at z
      exact z
    simp only [coeff,l,mul_left_comm (s _) ((-1:ℂ)^_),← mul_sum]
  have nz (u : Steps p) : s u ≠ 0 := by
    intro z
    have t := s.map_add_eq_mul u (-u)
    rw [add_neg_cancel,AddChar.map_zero_eq_one,z,zero_mul] at t
    exact one_ne_zero t
  obtain ⟨a,d,rfl|rfl⟩ := has_view.mp vw
  · rw [tr];simp [nz]
  rw [fl,tr];simp [nz]

theorem fixed (a : Steps p) (eq : ones v = dilate a.toMul.val (ones v)) :
    step 0 a.toMul v = v := by
  funext i
  have h : i*a.toMul.val ∈ ones v ↔ i ∈ ones v := by
    conv_lhs => rw [eq]
    rw [dilate,mem_image,mul_comm]
    exact ⟨fun ⟨j,hj,e⟩ => mul_left_cancel₀ a.toMul.ne_zero e ▸ hj,fun hi => ⟨i,hi,rfl⟩⟩
  simpa [step,ones] using h

theorem fixed_at (a : Steps p) (eq : ones v = dilate a.toMul.val (ones v))
    {s : AddChar (Steps p) ℂ} (l : Live v s) : s a = 1 := by
  obtain ⟨i,hi⟩ := l
  apply period (f:=fun d => light 3 v d i) _ hi
  intro d
  have h := shifted (d.toMul,false,i.val) v 0 a.toMul false
  change feature (step 0 a.toMul v) d.toMul false i.val = feature v (d.toMul*a.toMul).val false i.val at h
  rw [fixed a eq,mul_comm] at h
  exact congrArg Complex.ofReal h.symm

theorem asymmetric (hp : Odd p) (dvd : 12 ∣ p-1) (two : pairFourier (ones v) 2 ≠ 0)
    (q : Quiet v) (vw : w ∈ views v) :
    (∃ h : ZMod p, IsPrimitiveRoot h 3 ∧ ones w ≠ dilate h (ones w)) ∧
      ones w ≠ Midpoint.refl (ones w) := by
  have lift (n : ℕ) (live : Live v (mode p n)) : Live w (mode p n) := by
    obtain ⟨i,e⟩ := live
    exact ⟨i,(view_channel vw _ _).mpr e⟩
  obtain ⟨g,hg⟩ := Binary.generator (G := Steps p)
  obtain ⟨a,ha⟩ := exists_turn hg (show 3 ∣ p-1 by omega)
  refine ⟨⟨_,root ha,fun e => ?_⟩, fun e => ?_⟩
  · have h := fixed_at a e (lift 2 ⟨⟨[0,1],by simp⟩,at_two dvd two⟩)
    rw [mode_trivial,← orderOf_dvd_iff_pow_eq_one,ha] at h
    omega
  obtain ⟨n,o,_,l⟩ := equilateral hp dvd two q
  have eq : ones w = dilate (Additive.ofMul (-1 : Dir p)).toMul.val (ones w) := by
    simpa [dilate, Midpoint.refl] using e
  have h := fixed_at _ eq (lift n l)
  rw [mode_odd hp o] at h
  norm_num at h

theorem choose_word (hp : Odd p) (dvd : 12 ∣ p-1) (two : pairFourier (ones v) 2 ≠ 0)
    (q : Quiet v) :
    ∃ w ∈ views v, 0 < (ones w).card ∧ 2*(ones w).card < p ∧ ∑ x ∈ ones w, x = 0 := by
  obtain ⟨y,hy,small⟩ : ∃ y ∈ views v, 2*(ones y).card < p := by
    by_cases le : 2*(ones v).card < p
    · exact ⟨v,self_mem v,le⟩
    have card : (ones (flip v)).card + (ones v).card = p := by
      apply Nat.cast_injective (R:=ℝ)
      rw [Nat.cast_add,← wt_card,← wt_card,wt_flip,sub_add_cancel]
    obtain ⟨m,hm⟩ := hp
    exact ⟨flip v,complement v,by omega⟩
  have pos : 0 < (ones y).card := by
    by_contra! nn
    apply (asymmetric hp dvd two q hy).2
    rw [card_eq_zero.mp (by omega : (ones y).card = 0)]
    simp [Midpoint.refl]
  obtain ⟨w,hw,wt',_,sum,_⟩ := center_word y pos (by omega)
  rw [wt_card,wt_card,Nat.cast_inj] at wt'
  exact ⟨w,cap p _ _ ((view_eq hw _).trans (view_eq hy _)), by omega,by omega,sum⟩

assert_kernel_only choose_word
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
