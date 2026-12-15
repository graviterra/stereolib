import TetraStereo.Combinatorics.UniversalGaugePinned
import TetraStereo.Combinatorics.UniversalGaugeReadings

/-!
# Pinned optimum for pair readings

A nonempty pin query always has a witness of at most two pins.
The same pair witnesses the exact optimum across all tolerances.
This statement concerns feasibility with the pins. It does not
require that the remaining assignments for the two problems agree.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge

variable {I A W : Type} {o : Ops W} {val : W → ℝ} {ε : ℝ}
  {rs : List (Reading I W)} {ls ps : List (Lit I)} {Z : Grid (Lit I) W}

private theorem peak_source (h : Interprets o val) (f : A → W) (xs : List A)
    (pos : 0 < val (peak o f xs)) : ∃ i ∈ xs, val (peak o f xs) = val (f i) := by
  induction xs with
  | nil => simp [peak,h.zero] at pos
  | cons j js ih =>
    rw [peak,h.hi] at pos ⊢
    rcases le_total (val (peak o f js)) (val (f j)) with le|le
    · exact ⟨j,List.mem_cons_self,max_eq_left le⟩
    rw [max_eq_right le] at pos ⊢
    obtain ⟨i,mem,eq⟩ := ih pos
    exact ⟨i,List.mem_cons_of_mem _ mem,eq⟩

theorem pinPeak_source (h : Interprets o val) (pos : 0 < val (pinPeak o Z ps)) :
    ∃ u ∈ ps, ∃ v ∈ ps, val (pinPeak o Z ps) = val (Z u (opp v)) := by
  unfold pinPeak at pos ⊢
  obtain ⟨u,hu,eu⟩ := peak_source h _ _ pos
  obtain ⟨v,hv,ev⟩ := peak_source h _ _ (pos.trans_eq eu)
  exact ⟨u,hu,v,hv,eu.trans ev⟩

private theorem pair_in {u v : Lit I} (hu : u ∈ ps) (hv : v ∈ ps) : [u,v] ⊆ ps := by
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> assumption

theorem pinnedCritical_pair (h : Interprets o val) (ls : List (Lit I))
    (nonempty : ps ≠ []) :
    ∃ u ∈ ps, ∃ v ∈ ps, val (pinnedCritical o Z ls ps) = val (pinnedCritical o Z ls [u,v]) := by
  have limit : 0 ≤ val (pinPeak o Z ps) ∧
      ∀ i ∈ ps, ∀ j ∈ ps, val (Z i (opp j)) ≤ val (pinPeak o Z ps) :=
    (pinPeak_le h).mp le_rfl
  have upper (u v : Lit I) (hu : u ∈ ps) (hv : v ∈ ps) :
      val (pinPeak o Z [u,v]) ≤ val (pinPeak o Z ps) :=
    (pinPeak_le h).mpr ⟨limit.1,fun i hi j hj =>
      limit.2 i (pair_in hu hv hi) j (pair_in hu hv hj)⟩
  suffices ∃ u ∈ ps, ∃ v ∈ ps, val (pinPeak o Z ps) = val (pinPeak o Z [u,v]) by
    obtain ⟨u,hu,v,hv,eq⟩ := this
    exact ⟨u,hu,v,hv,by rw [pinnedCritical,pinnedCritical,h.hi,h.hi,eq]⟩
  rcases lt_or_eq_of_le limit.1 with pos|eq
  · obtain ⟨u,hu,v,hv,src⟩ := pinPeak_source h pos
    have pair := (pinPeak_le (Z := Z) (ps := [u,v]) h).mp le_rfl
    exact ⟨u,hu,v,hv,le_antisymm (src.trans_le (pair.2 u (by simp) v (by simp)))
      (upper u v hu hv)⟩
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil ps nonempty
  have pair := (pinPeak_le (Z := Z) (ps := [u,u]) h).mp le_rfl
  exact ⟨u,hu,u,hu,le_antisymm (eq.symm.trans_le pair.1) (upper u u hu hu)⟩

variable [DecidableEq I]

theorem optimum_pinned_iff (h : Interprets o val) (cover : ∀ u, u ∈ ls) :
    NoOpposites ps ∧ val (pinnedCritical o (prepare o rs ls) ls ps) ≤ ε ↔
      0 ≤ ε ∧ ∃ x, Fits val rs ε x ∧ Pins x ps := by
  rw [prepare,pinned_iff h cover (build_dual h)]
  exact and_congr_right fun he => exists_congr fun _ =>
    and_congr_left' ((build_iff h he).trans respects_iff)

theorem optimum_pinned_fits (h : Interprets o val) (cover : ∀ u, u ∈ ls)
    (consistent : NoOpposites ps) :
    let b := pinnedBest o (prepare o rs ls) ls ps
    0 ≤ val b.1 ∧ Fits val rs (val b.1) b.2 ∧ Pins b.2 ps := by
  have b := pinnedBest_sound (D := build o (rs.flatMap Reading.bans)) h cover
    (fun _ => build_dual h) consistent
  exact ⟨b.1,respects_iff.mp ((build_iff h b.1).mp b.2.1),b.2.2⟩

theorem queryPins_optimal (h : Interprets o val) (cover : ∀ u, u ∈ ls) {b : W × (I → Bool)}
    (result : queryPins o (prepare o rs ls) ls ps = some b) :
    0 ≤ val b.1 ∧ Fits val rs (val b.1) b.2 ∧ Pins b.2 ps ∧
      ∀ ε x, 0 ≤ ε → Fits val rs ε x → Pins x ps → val b.1 ≤ ε := by
  obtain ⟨consistent,rfl⟩ := queryPins_some.mp result
  have best := optimum_pinned_fits (rs := rs) h cover consistent
  exact ⟨best.1,best.2.1,best.2.2,fun _ x he fit pin =>
    ((optimum_pinned_iff h cover).mpr ⟨he,x,fit,pin⟩).2⟩

theorem queryPins_infeasible (h : Interprets o val) (cover : ∀ u, u ∈ ls) :
    queryPins o (prepare o rs ls) ls ps = none ↔
      ¬ ∃ ε x, Fits val rs ε x ∧ Pins x ps := by
  rw [queryPins_none]
  constructor
  · exact fun bad ⟨_,_,_,pin⟩ => bad pin.noOpposites
  intro impossible consistent
  have ok := optimum_pinned_fits (rs := rs) h cover consistent
  exact impossible ⟨_,_,ok.2⟩

/-- Choose one pair once, before any tolerance is specified. -/
theorem witness_pair (h : Interprets o val) (cover : ∀ u, u ∈ ls) (nonempty : ps ≠ []) :
    ∃ u ∈ ps, ∃ v ∈ ps, ∀ ε : ℝ, 0 ≤ ε →
      ((∃ x, Fits val rs ε x ∧ Pins x ps) ↔ (∃ x, Fits val rs ε x ∧ Pins x [u,v])) := by
  by_cases good : NoOpposites ps
  · obtain ⟨u,hu,v,hv,eq⟩ := pinnedCritical_pair (Z := prepare o rs ls) h ls nonempty
    have both : NoOpposites [u,v] :=
      fun _ hi _ hj => good _ (pair_in hu hv hi) _ (pair_in hu hv hj)
    refine ⟨u,hu,v,hv,fun ε he => ?_⟩
    have pin (qs : List (Lit I)) (ok : NoOpposites qs) :
        (∃ x, Fits val rs ε x ∧ Pins x qs) ↔
        val (pinnedCritical o (prepare o rs ls) ls qs) ≤ ε := by
      simpa only [ok,he,true_and] using
        (optimum_pinned_iff (rs := rs) (ps := qs) (ε := ε) h cover).symm
    rw [pin ps good,pin [u,v] both,eq]
  have bad := good
  unfold NoOpposites at bad
  push Not at bad
  obtain ⟨u,hu,v,hv,eq⟩ := bad
  have clash : ¬ NoOpposites [u,v] := fun ok => ok u (by simp) v (by simp) eq
  exact ⟨u,hu,v,hv,fun _ _ => iff_of_false
    (fun ⟨_,_,pin⟩ => good pin.noOpposites) (fun ⟨_,_,pin⟩ => clash pin.noOpposites)⟩

assert_kernel_only pinPeak_source
assert_kernel_only pinnedCritical_pair
assert_kernel_only optimum_pinned_iff
assert_kernel_only optimum_pinned_fits
assert_kernel_only queryPins_optimal
assert_kernel_only queryPins_infeasible
assert_kernel_only witness_pair
end TetraStereo.Combinatorics.UniversalStereo.Gauge
