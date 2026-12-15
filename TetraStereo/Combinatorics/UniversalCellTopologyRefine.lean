import TetraStereo.Combinatorics.UniversalCellTopologyConnected
import Mathlib.Tactic.Linarith

/-!
# Refinement of interval fibres by a prescribed sign

If the old fibre is a point or the function is constant on it, a
nonempty refinement keeps the fibre. Strict inequalities are open
conditions. In the remaining case a strictly monotone function on an
open interval changes sign around a zero. Nearby fibres keep points
of both signs arbitrarily close to that zero, so the intermediate
value theorem supplies a nearby zero without a root formula.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Set Filter Topology

variable {X : Type} [TopologicalSpace X] {B : Set X} {J I : X → Set ℝ}
  {f : X → ℝ → ℝ} {s : ℤ}

theorem Fibres.congr (h : Fibres B J) (he : ∀ x ∈ B, J x = I x) : Fibres B I := by
  refine ⟨fun x hx => he x hx ▸ h.nonempty x hx,fun x hx => he x hx ▸ h.interval x hx,?_,?_⟩
  · exact h.shape.imp (fun hs x hx => he x hx ▸ hs x hx) (fun ho x hx => he x hx ▸ ho x hx)
  intro x hx t ht U ho hu
  rw [← he x hx] at ht
  filter_upwards [self_mem_nhdsWithin,h.lower x hx t ht U ho hu] with y hy hv
  rwa [← he y hy]

private theorem mono_sign : Monotone (fun u : ℝ => sign u) := by
  intro a b hab
  change sign a ≤ sign b
  unfold sign
  split_ifs <;> norm_num <;> linarith

private theorem root {t : ℝ} (h : sign t = 0) : t = 0 := by
  rcases lt_trichotomy t 0 with ht|ht|ht
  · rw [sign_neg ht] at h; contradiction
  · exact ht
  · rw [sign_pos ht] at h; contradiction

private theorem open_sign (hs : s ≠ 0) : IsOpen {u : ℝ | sign u = s} := by
  rw [isOpen_iff_mem_nhds]
  intro t ht
  change sign t = s at ht
  rcases lt_trichotomy t 0 with h|h|h
  · exact mem_of_superset (Iio_mem_nhds h) (fun _ hu => (sign_neg hu).trans
      ((sign_neg h).symm.trans ht))
  · exact (hs (ht.symm.trans (h ▸ sign_zero))).elim
  exact mem_of_superset (Ioi_mem_nhds h) (fun _ hu => (sign_pos hu).trans
    ((sign_pos h).symm.trans ht))

omit [TopologicalSpace X] in
private theorem slice_interval {x : X} (h : (J x).OrdConnected)
    (hm : StrictMonoOn (f x) (J x) ∨ StrictAntiOn (f x) (J x)) :
    (slice J f s x).OrdConnected := by
  refine ordConnected_def.mpr ?_
  rintro a ⟨ha,hsa⟩ b ⟨hb,hsb⟩ t ht
  have hj := h.out ha hb ht
  refine ⟨hj,?_⟩
  rcases hm with hm|hm
  · exact le_antisymm ((mono_sign (hm.monotoneOn hj hb ht.2)).trans_eq hsb)
      (hsa.ge.trans (mono_sign (hm.monotoneOn ha hj ht.1)))
  exact le_antisymm ((mono_sign (hm.antitoneOn ha hj ht.1)).trans_eq hsa)
    (hsb.ge.trans (mono_sign (hm.antitoneOn hj hb ht.2)))

private theorem Fibres.root_lower (h : Fibres B J) (hf : Continuous (Function.uncurry f))
    {x : X} (hx : x ∈ B) (hJ : IsOpen (J x))
    (hm : StrictMonoOn (f x) (J x) ∨ StrictAntiOn (f x) (J x))
    {t : ℝ} (ht : t ∈ slice J f 0 x) {U : Set ℝ} (ho : IsOpen U) (hu : t ∈ U) :
    ∀ᶠ y in 𝓝[B] x, ∃ v ∈ slice J f 0 y, v ∈ U := by
  obtain ⟨l,u,⟨hl,hu'⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((hJ.inter ho).mem_nhds (show t ∈ J x ∩ U from ⟨ht.1,hu⟩))
  let V := Ioo l u
  obtain ⟨a,hla,hat⟩ := exists_between hl
  obtain ⟨b,htb,hbu⟩ := exists_between hu'
  have ha : a ∈ V := ⟨hla,hat.trans hu'⟩
  have hb : b ∈ V := ⟨hl.trans htb,hbu⟩
  have hfa : a ∈ J x := (sub ha).1
  have hfb : b ∈ J x := (sub hb).1
  have ht0 := root ht.2
  have signs : (∃ z ∈ J x ∩ V, f x z ∈ Iio 0) ∧ (∃ z ∈ J x ∩ V, f x z ∈ Ioi 0) := by
    rcases hm with hmono|hanti
    · exact ⟨⟨a,⟨hfa,ha⟩,(hmono hfa ht.1 hat).trans_eq ht0⟩,
        ⟨b,⟨hfb,hb⟩,ht0.symm.trans_lt (hmono ht.1 hfb htb)⟩⟩
    exact ⟨⟨b,⟨hfb,hb⟩,(hanti ht.1 hfb htb).trans_eq ht0⟩,
      ⟨a,⟨hfa,ha⟩,ht0.symm.trans_lt (hanti hfa ht.1 hat)⟩⟩
  have keep {W : Set ℝ} (hw : IsOpen W) (hit : ∃ z ∈ J x ∩ V, f x z ∈ W) :
      ∀ᶠ y in 𝓝[B] x, ∃ z ∈ J y ∩ V, f y z ∈ W := by
    obtain ⟨z,⟨hz,hzv⟩,hzw⟩ := hit
    have op : IsOpen (Prod.snd ⁻¹' V ∩ Function.uncurry f ⁻¹' W) :=
      (isOpen_Ioo.preimage continuous_snd).inter (hw.preimage hf)
    filter_upwards [h.meet_open hx op ⟨z,hz,hzv,hzw⟩] with y hy
    obtain ⟨v,hv,hvv,hvw⟩ := hy
    exact ⟨v,⟨hv,hvv⟩,hvw⟩
  filter_upwards [self_mem_nhdsWithin,keep isOpen_Iio signs.1,keep isOpen_Ioi signs.2]
    with y hy hneg hpos
  obtain ⟨v,hv,hv0⟩ := hneg
  obtain ⟨w,hw,hw0⟩ := hpos
  have c : Continuous (f y) := hf.comp (continuous_const.prodMk continuous_id)
  have conn : IsPreconnected (J y ∩ V) := ((h.interval y hy).inter ordConnected_Ioo).isPreconnected
  obtain ⟨z,hz,hz0⟩ := conn.intermediate_value hv hw c.continuousOn
    (show (0 : ℝ) ∈ Icc (f y v) (f y w) from ⟨le_of_lt hv0,le_of_lt hw0⟩)
  exact ⟨z,⟨hz.1,by rw [hz0,sign_zero]⟩,(sub hz.2).2⟩

theorem Fibres.refine (h : Fibres B J) (hf : Continuous (Function.uncurry f))
    (hm : Behaviour B J f) (s : ℤ) (hne : ∀ x ∈ B, (slice J f s x).Nonempty) :
    Fibres B (slice J f s) := by
  rcases h.shape with single|op
  · apply h.congr
    intro x hx
    obtain ⟨v,hv⟩ := hne x hx
    exact Subset.antisymm (fun t ht => (single x hx ht hv.1).symm ▸ hv) fun _ ht => ht.1
  rcases hm with flat|strict
  · apply h.congr
    intro x hx
    obtain ⟨v,hv⟩ := hne x hx
    exact Subset.antisymm (fun t ht => ⟨ht,by rw [flat x hx t ht v hv.1,hv.2]⟩) fun _ ht => ht.1
  refine ⟨hne,fun x hx => slice_interval (h.interval x hx) (strict x hx),?_,?_⟩
  · by_cases hs : s = 0
    · subst s
      left
      intro x hx a ha b hb
      have inj : InjOn (f x) (J x) :=
        (strict x hx).elim StrictMonoOn.injOn StrictAntiOn.injOn
      exact inj ha.1 hb.1 ((root ha.2).trans (root hb.2).symm)
    right
    intro x hx
    have c : Continuous (f x) := hf.comp (continuous_const.prodMk continuous_id)
    exact (op x hx).inter ((open_sign hs).preimage c)
  intro x hx t ht U ho hu
  by_cases hs : s = 0
  · subst s
    exact h.root_lower hf hx (op x hx) (strict x hx) ht ho hu
  have hopen := ((open_sign hs).preimage hf).inter (ho.preimage continuous_snd)
  filter_upwards [h.meet_open hx hopen ⟨t,ht.1,ht.2,hu⟩] with y hy
  obtain ⟨v,hv,hvs,hvu⟩ := hy
  exact ⟨v,⟨hv,hvs⟩,hvu⟩

assert_kernel_only Fibres.congr
assert_kernel_only Fibres.root_lower
assert_kernel_only Fibres.refine

end TetraStereo.Combinatorics.Universal.Cell
