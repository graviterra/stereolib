import TetraStereo.Engine.RingRotorSplitStorageCouple

/-! # A prescribed translation through open cells of a bi-Lipschitz frame -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
open scoped NNReal
variable {ι : Type*} [Fintype ι] {S : Schedule ι}

lemma local_translation {K L : NNReal} {F : (ι → ℝ) → (ι → ℝ)}
    (hl : LipschitzWith K F) (ha : AntilipschitzWith L F) (ho : Function.Surjective F)
    {U : Set (ι → ℝ)} (hu : IsOpen U) {a b : ι → ℝ} (hx : a ∈ U) (hy : b ∈ U) :
    Match (white ι) (fun x y => x ∈ U ∧ y ∈ U ∧ F x - F y = F a - F b) := by
  intro P Q hP hQ
  let e := Equiv.ofBijective F ⟨ha.injective,ho⟩
  let G := e.symm
  have hr : Function.RightInverse G F := e.apply_symm_apply
  have hg := ha.to_rightInverse hr
  have hi := hl.to_rightInverse hr
  have hc : Class (volume.map G) volume := bilip hg hi e.symm.surjective
  let d := F a - F b
  let H := fun x => G (d+x)
  have hm : Measurable (d + ·) := by fun_prop
  have ht : (volume : Measure (ι → ℝ)).map (d + ·) = volume :=
    Measure.IsAddLeftInvariant.map_add_left_eq_self _
  have hv : (volume : Measure (ι → ℝ)).map H ≪ white ι := by
    change volume.map (G ∘ (d + ·)) ≪ _
    rw [← Measure.map_map hg.continuous.measurable hm,ht]
    exact hc.1.trans white_volume.2
  have hp : ∀ᵐ z ∂volume, P (H z) := ae_of_ae_map
    (hg.continuous.measurable.comp hm).aemeasurable (hP.filter_mono hv.ae_le)
  have hq : ∀ᵐ z ∂volume, Q (G z) := ae_of_ae_map
    hg.continuous.measurable.aemeasurable
    (hQ.filter_mono (hc.1.trans white_volume.2).ae_le)
  have hgo := hg.continuous
  have hho : Continuous H := hgo.comp (continuous_const.add continuous_id)
  have hmem : F b ∈ H ⁻¹' U ∩ G ⁻¹' U := by
    have h : ∀ u, G (F u) = u := e.symm_apply_apply
    simpa only [mem_inter_iff,mem_preimage,H,d,sub_add_cancel,h] using And.intro hx hy
  obtain ⟨z,hz,hz₁,hz₂⟩ := witness volume
    ((hu.preimage hho).inter (hu.preimage hgo)) ⟨_,hmem⟩ (hp.and hq)
  exact ⟨H z,G z,hz₁,hz₂,hz.1,hz.2,by unfold H; rw [hr _,hr _,add_sub_cancel_right]⟩

/-- A lower Lipschitz bound for each row suffices. The inverse constants
need not be uniformly bounded in the frame index. -/
def Invertible (S : Schedule ι) : Prop := ∀ n,
  (∃ L : NNReal, AntilipschitzWith L (frame S n)) ∧ Function.Surjective (frame S n)

def related (D : Device ι) (S : Schedule ι) (n : ℕ) (d x y : ι → ℝ) :=
  term S n x - term S n y = d ∧ (x = y ∨ ∃ r, x ∈ D.cell n r ∧ y ∈ D.cell n r)

theorem frame_match (D : Device ι) (H : CompactSteps S) (hi : Invertible S)
    {n : ℕ} {d : ι → ℝ} (hd : d ∈ (D.cells H.opened).row n) :
    Match (white ι) (D.related S n d) := by
  by_cases hz : d = 0
  · exact diagonal _ (fun x => ⟨by rw [sub_self,hz],Or.inl rfl⟩)
  obtain ⟨r,a,b,hx,hy,rfl⟩ := hd
  have hu := ((D.cells H.opened).regular n r).resolve_right
    (fun h => hz (by rw [h hx hy,sub_self]))
  obtain ⟨⟨_,ha⟩,ho⟩ := hi n
  have hl : LipschitzWith ⟨H.hi,H.hhi.le⟩ (frame S n) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm,dist_eq_norm]
      exact H.lip n x y
  intro P Q hP hQ
  obtain ⟨x,y,hx',hy',hu',hv',he⟩ := local_translation hl ha ho hu hx hy P Q hP hQ
  refine ⟨x,y,hx',hy',?_,Or.inr ⟨r,hu',hv'⟩⟩
  funext i
  simp only [Pi.sub_apply,term,← sub_div]
  exact congrArg (· / scale S (n+1)) (congrFun he i)

assert_kernel_only local_translation
assert_kernel_only frame_match
end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
