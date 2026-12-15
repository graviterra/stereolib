import TetraStereo.Combinatorics.UniversalFlipBridge
import TetraStereo.Combinatorics.UniversalFlipCutSegment
import TetraStereo.Combinatorics.UniversalFlipLiftRealize

/-!
# A bad corner detects a physical flat state

The extreme table itself need not be realizable. An admissible starting
point is used to extract a positive semidefinite boundary table.
-/

namespace TetraStereo.Combinatorics.Universal.Flip
open UniversalStereo UniversalStereo.Shape HexagonStrip Set

noncomputable section

def region (lo hi : Table) : Set Pose := {p | Box lo hi (lengths p)}

theorem clean_blend {s u : Table} (hs : Clean s) (hu : Clean u) (t : ℝ) :
    Clean (blend s u t) :=
  ⟨fun i j => by simp only [blend,hs.1 i j,hu.1 i j],fun i => by simp [blend,hs.2,hu.2]⟩

theorem flat_iff_bad {lo hi : Table} (l : Clean lo) (h : Clean hi)
    {p : Pose} (hp : p ∈ region lo hi) :
    (∃ r ∈ region lo hi, orient r = 0) ↔ ∃ c, Split c ∧ ¬ PD (cut lo hi c) := by
  have b : Box lo hi (lengths p) := hp
  rw [← singular_iff_bad_cut_with b (lengths_psd p) Clean
    (fun c _ t _ => clean_blend (lengths_clean _) (clean_cut l h c) t)]
  constructor
  · rintro ⟨r,hr,e⟩
    exact ⟨_,hr,lengths_psd r,fun hd => (lengths_pd r).mp hd e,lengths_clean r⟩
  rintro ⟨m,hm,d,bad,c⟩
  obtain ⟨r,hr⟩ := realize_of_psd m c.1 c.2 ((psd_iff c).mp d)
  have eq : lengths r = m := funext fun i => funext (hr i)
  refine ⟨r,show Box lo hi (lengths r) from eq.symm ▸ hm,?_⟩
  by_contra ne
  exact bad (eq ▸ (lengths_pd r).mpr ne)

theorem continuous_orient : Continuous orient := by
  unfold orient volumeAt HexagonStrip.det
  fun_prop

theorem must_flat {R : Set Pose} {p q : Pose} (motion : JoinedIn R p q)
    (opp : orient p * orient q < 0) : ∃ r ∈ R, orient r = 0 := by
  obtain ⟨γ,inside⟩ := motion
  have s : p ∈ range γ := ⟨0,γ.source⟩
  have e : q ∈ range γ := ⟨1,γ.target⟩
  rcases mul_neg_iff.mp opp with ⟨a,b⟩|⟨a,b⟩
  · obtain ⟨_,⟨t,rfl⟩,h⟩ := (isPreconnected_range γ.continuous).intermediate_value e s continuous_orient.continuousOn
      (show (0:ℝ) ∈ Icc (orient q) (orient p) from ⟨b.le,a.le⟩)
    exact ⟨_,inside t,h⟩
  obtain ⟨_,⟨t,rfl⟩,h⟩ := (isPreconnected_range γ.continuous).intermediate_value s e continuous_orient.continuousOn
    (show (0:ℝ) ∈ Icc (orient p) (orient q) from ⟨a.le,b.le⟩)
  exact ⟨_,inside t,h⟩

assert_kernel_only flat_iff_bad
assert_kernel_only continuous_orient
assert_kernel_only must_flat
end
end TetraStereo.Combinatorics.Universal.Flip
