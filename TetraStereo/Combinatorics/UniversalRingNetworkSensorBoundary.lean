import TetraStereo.Combinatorics.UniversalRingNetworkSensorStiff
import TetraStereo.Combinatorics.UniversalRingNetworkSensorQuinolSwing

/-!
# A single noise value distinguishes the two hydroquinone models

All thresholds and errors here are in squared units of 0.01 Å.
The quantifiers range over real positions of fourteen explicit atoms.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open Quinol Quinol.Role SensorOrbit
namespace Endpoint
theorem graph (g : Perm Site) : g ∈ K ↔ ∀ i j, Bond (g i) (g j) ↔ Bond i j :=
  (candidates_iff g).trans (four g).symm

theorem interpretation (extra : (Site → V) → Prop) (r : ℝ) :
    survives extra r ↔
      ∃ᶠ q in 𝓝 refPose, legal Bond refPose extra q ∧
        (∀ g ∈ support Bond, Preserved (table q) g → g = 1) ∧
        ∀ F, Within (table q) F r → ∀ g ∈ support Bond,
          ∀ i j, F (i,j) < 84100 ↔ F (g i,g j) < 84100 := by
  constructor
  · intro w
    refine Frequently.mono w ?_
    rintro q ⟨⟨v,a⟩,z⟩
    refine ⟨v,fun g b h => Classical.byContradiction fun ne =>
      z g ⟨(graph g).mpr b,ne⟩ h,fun F u g b i j => ?_⟩
    exact a F u 84100 rfl (i,j) (g i,g j) ⟨g,(graph g).mpr b,rfl⟩
  intro w
  refine w.mono ?_
  rintro q ⟨v,z,a⟩
  refine ⟨⟨v,?_⟩,fun g b h => b.2 (z g ((graph g).mp b.1) h)⟩
  rintro F u t m ⟨i,j⟩ _ ⟨g,b,rfl⟩
  have e : t = 84100 := m
  subst t
  exact a F u g ((graph g).mp b) i j

theorem endpoint_free : survives (fun _ => True) 3127 := by
  rw [endpoint_iff]
  refine inward_swing.mono ?_
  rintro q ⟨lock,inj,f,a⟩
  exact ⟨⟨⟨lock,inj,trivial⟩,a⟩,fun g m h => m.2 (f g h)⟩

theorem weaken {E : (Site → V) → Prop} {s r : ℝ} (le : s ≤ r)
    (h : survives E r) : survives E s :=
  Frequently.mono h fun _ a =>
    ⟨⟨a.1.1,fun F v => a.1.2 F (fun i => (v i).trans le)⟩,a.2⟩

/-- Equal suprema, different endpoint inclusion. The only error
radius where these two observation experiments disagree is 3127. -/
theorem split_limit (r : ℝ) (h : 0 ≤ r) :
    (survives (fun _ => True) r ↔ r ≤ 3127) ∧
    (survives InternalCoordinates r ↔ r < 3127) := by
  rcases h.eq_or_lt with e|e
  · subst r
    exact ⟨iff_of_true (weaken (by norm_num) endpoint_free) (by norm_num),
      iff_of_true (weaken (show (0:ℝ) ≤ 1 by norm_num) (positive (by norm_num) (by norm_num)))
        (by norm_num)⟩
  exact ⟨⟨upper e,fun u => weaken u endpoint_free⟩,fixed_angles e⟩

theorem distinguish (r : ℝ) (h : 0 ≤ r) :
    (survives (fun _ => True) r ∧ ¬ survives InternalCoordinates r) ↔ r = 3127 := by
  rw [(split_limit _ h).1,(split_limit _ h).2,not_lt,le_antisymm_iff]

assert_kernel_only graph
assert_kernel_only interpretation
assert_kernel_only endpoint_free
assert_kernel_only weaken
assert_kernel_only split_limit
assert_kernel_only distinguish
end Endpoint
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor
