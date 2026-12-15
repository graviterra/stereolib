import TetraStereo.Combinatorics.UniversalEnergyLimit
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Compact restrictions of a motion problem

The missing limit points of K are the only obstruction to exhausting K
by the cuts below. Every compact subset that avoids their closure fits
in a single cut. Conversely, every point of every cut avoids this closure.
Thus the cuts capture all paths exactly when K is locally closed, and
capture a precisely identified part of any other set.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Exhaustion

open Set Metric

variable {X : Type} [MetricSpace X] {K : Set X} {x y : X}

/-- Points with a neighborhood free of missing limit points. -/
def core (K : Set X) := K \ closure (closure K \ K)

theorem core_eq_iff : core K = K ↔ IsLocallyClosed K := by
  rw [isLocallyClosed_iff_isOpen_coborder,coborder,isOpen_compl_iff]
  constructor
  · intro h
    apply closure_subset_iff_isClosed.mp
    intro z hz
    refine ⟨closure_mono (show closure K \ K ⊆ closure K from diff_subset) hz |>
      (show closure (closure K) ⊆ closure K by rw [closure_closure]),?_⟩
    intro hk
    have hh : z ∈ core K := h.symm ▸ hk
    exact hh.2 hz
  · intro hc
    exact Set.Subset.antisymm diff_subset (fun z hz =>
      ⟨hz,fun h => ((closure_subset_iff_isClosed.mpr hc) h).2 hz⟩)

theorem core_iff : x ∈ core K ↔
    x ∈ K ∧ ∃ r : ℝ, 0 < r ∧ ∀ w ∈ closure K \ K, r ≤ dist x w := by
  change (x ∈ K ∧ x ∉ closure (closure K \ K)) ↔ _
  rw [Metric.mem_closure_iff]
  refine and_congr_right fun _ => ?_
  rw [not_forall]
  simp only [Classical.not_imp,not_exists,not_and,not_lt]

variable [Zero X]

/-- Closed norm bound and positive clearance from all excluded limit points.
For a closed set only the norm bound matters. -/
def cut (K : Set X) (n : ℕ) :=
  {z | z ∈ K ∧ dist z 0 ≤ (n : ℝ) ∧ ∀ w ∈ closure K \ K, 1/((n : ℝ)+1) ≤ dist z w}

theorem cut_mono (K : Set X) : Monotone (cut K) := by
  intro m n h z hz
  have he : (m : ℝ) ≤ n := by exact_mod_cast h
  exact ⟨hz.1,hz.2.1.trans he,fun w hw =>
    (one_div_le_one_div_of_le (by positivity) (add_le_add_left he 1)).trans (hz.2.2 w hw)⟩

theorem cut_subset_core (K : Set X) (n : ℕ) : cut K n ⊆ core K :=
  fun _ h => core_iff.mpr ⟨h.1,_,by positivity,h.2.2⟩

theorem isCompact_cut [ProperSpace X] (K : Set X) (n : ℕ) : IsCompact (cut K n) := by
  let r := 1/((n : ℝ)+1)
  have eq : cut K n =
      closedBall 0 (n : ℝ) ∩ closure K ∩ (thickening r (closure K \ K))ᶜ := by
    ext z
    constructor
    · rintro ⟨hz,hd,hs⟩
      refine ⟨⟨hd,subset_closure hz⟩,?_⟩
      intro hm
      obtain ⟨w,hw,hwz⟩ := mem_thickening_iff.mp hm
      exact (hs w hw).not_gt hwz
    · rintro ⟨⟨hd,hz⟩,hs⟩
      refine ⟨?_,hd,?_⟩
      · by_contra h
        exact hs (self_subset_thickening (show 0 < r by unfold r; positivity) _ ⟨hz,h⟩)
      · intro w hw
        exact le_of_not_gt fun h => hs (mem_thickening_iff.mpr ⟨w,hw,h⟩)
  rw [eq]
  exact ((isCompact_closedBall _ _).inter_right isClosed_closure).inter_right
    isOpen_thickening.isClosed_compl

theorem compact_subset_iff {S : Set X} (hs : IsCompact S) :
    S ⊆ core K ↔ ∃ n, S ⊆ cut K n := by
  constructor
  · intro h
    obtain ⟨r,hr,ht⟩ := hs.exists_thickening_subset_open
      (isClosed_closure (s := closure K \ K)).isOpen_compl (fun z hz => (h hz).2)
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hr
    obtain ⟨R,hR⟩ := hs.isBounded.subset_ball 0
    obtain ⟨l,hl⟩ := exists_nat_ge R
    refine ⟨max m l,?_⟩
    intro z hz
    refine ⟨(h hz).1,?_,?_⟩
    · exact ((mem_ball.mp (hR hz)).le.trans hl).trans (by exact_mod_cast le_max_right m l)
    · intro w hw
      have hle : (m : ℝ) ≤ (max m l : ℕ) := by exact_mod_cast le_max_left m l
      apply le_trans (one_div_le_one_div_of_le (by positivity) (add_le_add_left hle 1))
      apply hm.le.trans
      apply le_of_not_gt
      intro hwz
      exact ht (mem_thickening_iff.mpr ⟨z,hz,by rwa [dist_comm]⟩) (subset_closure hw)
  · rintro ⟨n,hn⟩
    exact hn.trans (cut_subset_core K n)

theorem locallyClosed_iff :
    IsLocallyClosed K ↔ ∀ S : Set X, IsCompact S → S ⊆ K → ∃ n, S ⊆ cut K n := by
  rw [← core_eq_iff]
  constructor
  · intro he S hs hsub
    exact (compact_subset_iff hs).mp (he.symm ▸ hsub)
  · intro h
    refine Set.Subset.antisymm diff_subset ?_
    intro z hz
    exact ((compact_subset_iff isCompact_singleton).mpr
      (h _ isCompact_singleton (singleton_subset_iff.mpr hz))) (mem_singleton z)

theorem path_iff_cut :
    JoinedIn (core K) x y ↔ ∃ n, JoinedIn (cut K n) x y := by
  constructor
  · rintro ⟨γ,hγ⟩
    obtain ⟨n,hn⟩ := (compact_subset_iff (isCompact_range γ.continuous)).mp
      (range_subset_iff.mpr hγ)
    exact ⟨n,γ,range_subset_iff.mp hn⟩
  · rintro ⟨n,hn⟩
    exact hn.mono (cut_subset_core K n)

theorem locallyClosed_iff_paths :
    IsLocallyClosed K ↔ ∀ x y : X, ∀ γ : Path x y,
      range γ ⊆ K → ∃ n, range γ ⊆ cut K n := by
  constructor
  · exact fun h _ _ γ => locallyClosed_iff.mp h _ (isCompact_range γ.continuous)
  · intro h
    rw [← core_eq_iff]
    refine Set.Subset.antisymm diff_subset ?_
    intro z hz
    obtain ⟨n,hn⟩ := h z z (Path.refl z) (range_subset_iff.mpr (fun _ => hz))
    exact cut_subset_core K n (hn ⟨0,rfl⟩)

assert_kernel_only core_eq_iff
assert_kernel_only core_iff
assert_kernel_only cut_mono
assert_kernel_only isCompact_cut
assert_kernel_only compact_subset_iff
assert_kernel_only locallyClosed_iff
assert_kernel_only path_iff_cut
assert_kernel_only locallyClosed_iff_paths

end TetraStereo.Combinatorics.Universal.Energy.Exhaustion
