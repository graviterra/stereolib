import TetraStereo.Combinatorics.UniversalCellTopology

/-!
# Connectedness over an open projection

A product neighborhood and lower semicontinuity transport the fact
that a fibre meets an open set to nearby base points. A separation
of the total set would put each interval fibre on one side, and that
choice would then be locally constant on the base.
-/

namespace TetraStereo.Combinatorics.Universal.Cell

open Set Filter Topology

variable {X : Type} [TopologicalSpace X] {B : Set X} {J : X → Set ℝ}

theorem Fibres.meet_open (h : Fibres B J) {x : X} (hx : x ∈ B) {U : Set (X × ℝ)}
    (ho : IsOpen U) (hu : ∃ t ∈ J x, (x,t) ∈ U) :
    ∀ᶠ y in 𝓝[B] x, ∃ v ∈ J y, (y,v) ∈ U := by
  obtain ⟨t,ht,hxt⟩ := hu
  obtain ⟨V,W,hV,hxV,hW,htW,sub⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds hxt)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV),
    h.lower x hx t ht W hW htW] with y hy hw
  obtain ⟨v,hv,hvW⟩ := hw
  exact ⟨v,hv,sub ⟨hy,hvW⟩⟩

theorem Fibres.preconnected (h : Fibres B J) (hb : IsPreconnected B) :
    IsPreconnected {p : X × ℝ | p.1 ∈ B ∧ p.2 ∈ J p.1} := by
  intro U V hU hV cover hu hv
  by_contra hn
  let hits (W : Set (X × ℝ)) (x : X) := ∃ t ∈ J x, (x,t) ∈ W
  have disj (x : X) (hx : x ∈ B) (hu : hits U x) (hv : hits V x) : False := by
    let f : ℝ → X × ℝ := fun t => (x,t)
    have hf : Continuous f := continuous_const.prodMk continuous_id
    obtain ⟨t,ht,htu,htv⟩ := (h.interval x hx).isPreconnected
      (f ⁻¹' U) (f ⁻¹' V) (hU.preimage hf) (hV.preimage hf)
      (fun z hz => cover (show (x,z) ∈ {p : X × ℝ | p.1 ∈ B ∧ p.2 ∈ J p.1} from ⟨hx,hz⟩))
      hu hv
    exact hn ⟨(x,t),⟨hx,ht⟩,htu,htv⟩
  have agree (x : X) (hx : x ∈ B) : ∀ᶠ y in 𝓝[B] x, hits U x ↔ hits U y := by
    by_cases ha : hits U x
    · filter_upwards [h.meet_open hx hU ha] with y hy
      exact ⟨fun _ => hy,fun _ => ha⟩
    obtain ⟨t,ht⟩ := h.nonempty x hx
    have htv : (x,t) ∈ V := (cover (show (x,t) ∈ {p : X × ℝ | p.1 ∈ B ∧ p.2 ∈ J p.1}
      from ⟨hx,ht⟩)).resolve_left (fun hm => ha ⟨t,ht,hm⟩)
    filter_upwards [self_mem_nhdsWithin,h.meet_open hx hV ⟨t,ht,htv⟩] with y hy hyv
    exact iff_of_false ha (fun hyu => disj y hy hyu hyv)
  obtain ⟨⟨x,t⟩,⟨hx,ht⟩,hu⟩ := hu
  obtain ⟨⟨y,v⟩,⟨hy,hv⟩,hw⟩ := hv
  have eq := hb.induction₂ (fun a b => hits U a ↔ hits U b) agree
    (fun _ _ _ _ _ _ hab hbc => hab.trans hbc) (fun _ _ _ _ hab => hab.symm) hx hy
  exact disj y hy (eq.mp ⟨t,ht,hu⟩) ⟨v,hv,hw⟩

assert_kernel_only Fibres.meet_open
assert_kernel_only Fibres.preconnected

end TetraStereo.Combinatorics.Universal.Cell
