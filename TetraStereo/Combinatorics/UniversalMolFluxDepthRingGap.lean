import TetraStereo.Combinatorics.UniversalMolFluxDepthRingRise
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingLower
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingRiseSites

/-!
# An unbounded separation on one cycle

The same projected sites and the same spatial length on each bond
admit a two-level lift. A simple spatial polygon also exists, yet
every such polygon uses at least n+1 levels. Each bond has the
same absolute depth change.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth


namespace Ring

noncomputable def alternate : Profile := fun i _ => if i % 2 = 0 then 0 else 1

theorem alternating (n : ℕ) :
    closedEnds n alternate ∧ spatialBonds n alternate ∧ (levels n alternate).card = 2 := by
  have u : units n alternate := by
    intro i _ b
    unfold alternate
    split_ifs <;> first | norm_num1; done | omega
  have eq : levels n alternate = {0,1} := by
    ext x
    constructor
    · intro h
      obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp h
      unfold alternate
      split <;> simp
    intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact Finset.mem_image.mpr ⟨(0,false),by simp,by simp [alternate]⟩
    exact Finset.mem_image.mpr ⟨(1,false),by simp [top],by simp [alternate]⟩
  exact ⟨(closedEnds_iff _ _).mpr ⟨rfl,rfl⟩,(spatialBonds_iff _ _).mpr u,by simp [eq]⟩

def Simple (n : ℕ) (z : Profile) :=
  closedEnds n z ∧ spatialBonds n z ∧ clear n (place n z)

theorem ring_gap {n : ℕ} (hn : 0 < n) :
    2 * top n = 4*n + 2 ∧
    (∃ z, closedEnds n z ∧ spatialBonds n z ∧ (levels n z).card = 2) ∧
    (∃ z, Simple n z) ∧
    ∀ z, Simple n z → n < (levels n z).card := by
  refine ⟨by unfold top; omega,⟨_,alternating n⟩,
    ⟨rising,(closedEnds_iff _ _).mpr (rising_joins n),
      (spatialBonds_iff _ _).mpr (rising_units n),rising_clear hn⟩,?_⟩
  exact fun z h => lower ((spatialBonds_iff n z).mp h.2.1) h.2.2

theorem twenty_two :
    (∃ z, Simple 5 z) ∧ ∀ z, Simple 5 z → 6 ≤ (levels 5 z).card :=
  (ring_gap (n := 5) (by decide)).2.2

end Ring

assert_kernel_only Ring.alternating
assert_kernel_only Ring.ring_gap
assert_kernel_only Ring.twenty_two
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth

