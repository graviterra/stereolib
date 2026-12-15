import TetraStereo.Combinatorics.UniversalFlipCut
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue

/-!
# From a failed cut to a singular squared-distance form

Starting at any admissible positive semidefinite form, follow the segment
toward the offending corner. The first loss of positivity can be taken
at a positive semidefinite singular form. Extra conditions, such as
symmetry and zero diagonal, need only hold on these segments.
-/

namespace TetraStereo.Combinatorics.Universal.Flip

open Set Filter Topology

variable {I : Type*}

noncomputable def blend (s u : I → I → ℝ) (t : ℝ) (i j : I) : ℝ :=
  (1-t) * s i j + t * u i j

@[simp] theorem blend_zero (s u : I → I → ℝ) : blend s u 0 = s := by
  funext i j
  simp [blend]

@[simp] theorem blend_one (s u : I → I → ℝ) : blend s u 1 = u := by
  funext i j
  simp [blend]

theorem blend_mem {lo hi s u : I → I → ℝ} (hs : Box lo hi s) (hu : Box lo hi u)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Box lo hi (blend s u t) := by
  intro i j
  obtain ⟨a,b⟩ := hs i j
  obtain ⟨c,d⟩ := hu i j
  have nn : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  unfold blend
  constructor
  · linarith only [mul_le_mul_of_nonneg_left a nn,mul_le_mul_of_nonneg_left c ht.1]
  linarith only [mul_le_mul_of_nonneg_left b nn,mul_le_mul_of_nonneg_left d ht.1]

variable [Fintype I]

theorem PD.psd {s : I → I → ℝ} (h : PD s) : PSD s := by
  intro v hz
  by_cases hv : v = 0
  · simp [hv,form]
  exact (h v hz hv).le

theorem form_smul (s : I → I → ℝ) (v : I → ℝ) (r : ℝ) :
    form s (r • v) = r^2 * form s v := by
  simp only [form,Pi.smul_apply,smul_eq_mul,mul_neg,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private def unitBalanced (I : Type*) [Fintype I] : Set (I → ℝ) :=
  {v | ∑ i, v i = 0} ∩ Metric.sphere 0 1

private theorem pd_unit_iff (s : I → I → ℝ) :
    PD s ↔ ∀ v ∈ unitBalanced I, 0 < form s v := by
  constructor
  · rintro h v ⟨hz,hv⟩
    exact h v hz fun e => by simp [e] at hv
  intro h v hz ne
  have pos := norm_pos_iff.mpr ne
  have mem : ‖v‖⁻¹ • v ∈ unitBalanced I := by
    constructor
    · change ∑ i, (‖v‖⁻¹ • v) i = 0
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,hz,mul_zero]
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr pos),inv_mul_cancel₀ pos.ne']
  have hp := h _ mem
  rw [form_smul,mul_pos_iff_of_pos_left (sq_pos_of_pos (inv_pos.mpr pos))] at hp
  exact hp

theorem pd_open : IsOpen {s : I → I → ℝ | PD s} := by
  have hc : IsCompact (unitBalanced I) :=
    (isCompact_sphere (0 : I → ℝ) 1).inter_left (isClosed_eq (by fun_prop) continuous_const)
  rw [isOpen_iff_mem_nhds]
  intro s hs
  have near : ∀ᶠ u in 𝓝 s, ∀ v ∈ unitBalanced I, 0 < form u v := by
    apply hc.eventually_forall_of_forall_eventually
    intro v hv
    have ct : Continuous (fun z : (I → I → ℝ) × (I → ℝ) => form z.1 z.2) := by
      unfold form
      fun_prop
    exact (isOpen_lt continuous_const ct).mem_nhds ((pd_unit_iff s).mp hs v hv)
  exact near.mono fun u h => (pd_unit_iff u).mpr h

theorem psd_closed : IsClosed {s : I → I → ℝ | PSD s} := by
  have eq : {s : I → I → ℝ | PSD s} =
      ⋂ v : I → ℝ, ⋂ _h : ∑ i, v i = 0, {s | 0 ≤ form s v} := by
    ext s
    simp [PSD]
  rw [eq]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_le continuous_const (by unfold form; fun_prop)

/-- A non-PD corner can itself be indefinite. The segment gives an
admissible singular form without assuming that the corner is realizable. -/
theorem exists_singular (s u : I → I → ℝ) (ps : PSD s) (bad : ¬ PD u) :
    ∃ t ∈ Icc (0:ℝ) 1, PSD (blend s u t) ∧ ¬ PD (blend s u t) := by
  by_contra! h
  have ct : Continuous (blend s u) := by unfold blend; fun_prop
  let U := blend s u ⁻¹' {m | PD m}
  let V := blend s u ⁻¹' {m | PSD m}ᶜ
  have cover : Icc (0:ℝ) 1 ⊆ U ∪ V := by
    intro t ht
    by_cases ps' : PSD (blend s u t)
    · exact Or.inl (h t ht ps')
    exact Or.inr ps'
  have left : (Icc (0:ℝ) 1 ∩ U).Nonempty :=
    ⟨0,left_mem_Icc.mpr zero_le_one,h 0 (left_mem_Icc.mpr zero_le_one) (by simpa)⟩
  have right : (Icc (0:ℝ) 1 ∩ V).Nonempty := by
    refine ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
    change ¬ PSD (blend s u 1)
    intro a
    exact bad (by simpa using h 1 (right_mem_Icc.mpr zero_le_one) a)
  obtain ⟨t,_,hp,hn⟩ := isPreconnected_Icc U V (pd_open.preimage ct)
    (psd_closed.isOpen_compl.preimage ct) cover left right
  exact hn (PD.psd hp)

theorem singular_iff_bad_cut_with {lo hi s : I → I → ℝ} (hb : Box lo hi s) (ps : PSD s)
    (P : (I → I → ℝ) → Prop)
    (hp : ∀ c, Split c → ∀ t ∈ Icc (0:ℝ) 1, P (blend s (cut lo hi c) t)) :
    (∃ m, Box lo hi m ∧ PSD m ∧ ¬ PD m ∧ P m) ↔ ∃ c, Split c ∧ ¬ PD (cut lo hi c) := by
  have ord := fun i j => (hb i j).1.trans (hb i j).2
  constructor
  · rintro ⟨m,hm,_,bad,_⟩
    by_contra! h
    exact bad ((cut_iff lo hi ord).mp h m hm)
  rintro ⟨c,hc,bad⟩
  obtain ⟨t,ht,hp',hn⟩ := exists_singular s _ ps bad
  exact ⟨_,blend_mem hb (cut_box lo hi ord c) ht,hp',hn,hp c hc t ht⟩

theorem singular_iff_bad_cut {lo hi s : I → I → ℝ} (hb : Box lo hi s) (ps : PSD s) :
    (∃ m, Box lo hi m ∧ PSD m ∧ ¬ PD m) ↔ ∃ c, Split c ∧ ¬ PD (cut lo hi c) := by
  simpa using singular_iff_bad_cut_with hb ps (fun _ => True) (by simp)

theorem singular_iff_bad_cut_at {lo hi s : I → I → ℝ} (hb : Box lo hi s) (ps : PSD s)
    (a : I) :
    (∃ m, Box lo hi m ∧ PSD m ∧ ¬ PD m) ↔
    ∃ c, c a = false ∧ Split c ∧ ¬ PD (cut lo hi c) := by
  rw [singular_iff_bad_cut hb ps]
  constructor
  · rintro ⟨c,hc,bad⟩
    by_contra! h
    have ord := fun i j => (hb i j).1.trans (hb i j).2
    exact bad ((cut_iff_at lo hi ord a).mp h _ (cut_box lo hi ord c))
  rintro ⟨c,_,hc,bad⟩
  exact ⟨c,hc,bad⟩

assert_kernel_only exists_singular
assert_kernel_only singular_iff_bad_cut_with
assert_kernel_only singular_iff_bad_cut
assert_kernel_only singular_iff_bad_cut_at

end TetraStereo.Combinatorics.Universal.Flip
