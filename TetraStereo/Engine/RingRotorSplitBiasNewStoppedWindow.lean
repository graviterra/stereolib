import TetraStereo.Engine.RingRotorSplitBiasNewBeforeLaw

/-! # Cylinders of the continuous path kept through the minimum -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Wiener

variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℝ m} {μ : Measure Ω}
  {B : ℝ → Ω → ℝ} {s t : ℝ}

open BrownianPath Clock
variable [IsProbabilityMeasure μ] {a x y : ℝ}

def keptPath (ω : BrownianPath) : BrownianPath where
  value t := ω.value (min t (max 0 (seenFirst ω)))
  con := ω.con.comp (continuous_id.min continuous_const)
  start := by rw [min_eq_left (le_max_left _ _),ω.start]

def keptWindow (S : Finset ℝ) (V : ℝ → Set ℝ) (F : Set (ℝ × ℝ)) :=
  keptPath ⁻¹' window S V ∩ minRead ⁻¹' F

def remaining (a : ℝ) (T : Set ℝ) (F : Set (ℝ × ℝ)) :=
  {p : ℝ × ℝ | p.2 ≤ a ∧ -p.1 ∈ T ∧ p ∈ F}

variable {S : Finset ℝ} {V : ℝ → Set ℝ} {F : Set (ℝ × ℝ)}

theorem Process.keptPath_meas (P : Process μ ℱ B) : Measurable keptPath := by
  have he : Measurable (Function.uncurry (fun t : ℝ => atTime (max 0 t))) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => ω.con.comp (continuous_const.max continuous_id))
      (fun _ => visible_all _ (le_max_left _ _))
  apply measurable_generateFrom
  rintro _ ⟨S,hS,V,hV,rfl⟩
  have h : keptPath ⁻¹' window S V = ⋂ u ∈ S, (atTime u ∘ keptPath) ⁻¹' V u := by
    ext ω; simp [window,atTime]
  rw [h]
  apply S.measurableSet_biInter
  intro u hu
  have hm : Measurable (fun ω => min u (max 0 (seenFirst ω))) :=
    measurable_const.min (measurable_const.max P.seenFirst_meas)
  have hj := he.comp (hm.prodMk measurable_id)
  have hn : ∀ ω, 0 ≤ min u (max 0 (seenFirst ω)) :=
    fun _ => le_min (hS _ hu) (le_max_left _ _)
  simp only [Function.comp_def,Function.uncurry,id_eq,max_eq_right (hn _)] at hj
  exact hj (hV _)

theorem Process.keptWindow_meas (P : Process μ ℱ B) (hS : ∀ u ∈ S, 0 ≤ u)
    (hV : ∀ u, MeasurableSet (V u)) (hF : MeasurableSet F) :
    MeasurableSet (keptWindow S V F) :=
  (P.keptPath_meas (MeasurableSpace.measurableSet_generateFrom
    ⟨S,hS,V,hV,rfl⟩)).inter (P.minRead_meas hF)

theorem remaining_meas (a : ℝ) {T : Set ℝ} (hT : MeasurableSet T) (hF : MeasurableSet F) :
    MeasurableSet (remaining a T F) :=
  (measurableSet_le measurable_snd measurable_const).inter
    ((measurable_fst.neg hT).inter hF)

theorem FirstLow.kept {ω : BrownianPath} (h : FirstLow ω) (hS : ∀ u ∈ S, u ≤ a)
    (V : ℝ → Set ℝ) (F : Set (ℝ × ℝ)) :
    (ω ∈ keptWindow (insert a S) V F) =
      (ω ∈ beforeMin a (window (insert a S) V) F ∪
        keptWindow S V (remaining a (V a) F)) := by
  by_cases ha : a < seenFirst ω
  · have he (u) (hu : u ∈ insert a S) : (keptPath ω).value u = ω.value u := by
      have h' : u ≤ a := (Finset.mem_insert.mp hu).elim (fun h => h.le) (hS _)
      exact congrArg ω.value (min_eq_left ((h'.trans ha.le).trans (le_max_right _ _)))
    simp only [mem_union,keptWindow,mem_inter_iff,mem_preimage,beforeMin,mem_setOf_eq,ha,
      remaining,minRead,not_le_of_gt ha,true_and,false_and,and_false,or_false]
    exact propext (and_congr_left fun _ => forall_congr' fun u =>
      forall_congr' fun hu => by rw [he _ hu])
  have he : (keptPath ω).value a = -observedOffset ω := by
    change ω.value (min a (max 0 (seenFirst ω))) = _
    rw [max_eq_right h.nonneg,min_eq_right (not_lt.mp ha),h.hit]
  simp only [mem_union,keptWindow,mem_inter_iff,mem_preimage,beforeMin,mem_setOf_eq,ha,
    remaining,minRead,not_lt.mp ha,true_and,false_and,and_false,false_or,window,
    Finset.forall_mem_insert,he]
  apply propext
  tauto

assert_kernel_only Process.keptPath_meas
assert_kernel_only FirstLow.kept
end TetraStereo.Engine.RingSaddle.Wiener
