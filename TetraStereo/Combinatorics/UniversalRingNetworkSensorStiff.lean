import TetraStereo.Combinatorics.UniversalRingNetworkSensorMargin

/-!
# Exact loss of robust symmetry when the local angles are fixed

The full initial graph group survives on asymmetric placements for
every strictly positive squared-distance error below 0.3127 Å².
At equality two distinct distances must decrease despite a constant sum.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open Quinol Quinol.Role SensorOrbit
namespace Endpoint

def survives (extra : (Site → V) → Prop) (r : ℝ) :=
  persists Bond refPose extra required table R bank r

theorem lift_loss {q : Site → V} (h : InternalCoordinates q)
    (a : OrdinaryIdentifies Bond refPose (shape (table q))) : loses required q := by
  obtain ⟨y,z,c,t⟩ := chemistry_iff.mp h
  rw [t] at a
  have ne := (one_shape c).1.mp a
  have notBoth := not_or.mp (mt ((pair_iff c).trans (height_iff c)).mp ne)
  intro g k w
  rw [t] at w
  rcases (candidates_iff _).mp k.1 with rfl|rfl|rfl|rfl
  · exact k.2 rfl
  · exact notBoth.1 (fixA_forces_B ⟨y,z,c,rfl⟩ w)
  · exact notBoth.1 w
  exact notBoth.2 w

theorem geometry :
    ∃ᶠ q in 𝓝 refPose, legal Bond refPose InternalCoordinates q ∧ loses required q := by
  have i : Function.Injective refPose := pose_injective _ _
  have h : InternalCoordinates refPose := internal_iff.mpr (local_geometry ref_circle)
  apply ((tilt h false).and_eventually (keep_injective i)).mono
  rintro q ⟨⟨a,_,_,u⟩,inj⟩
  exact ⟨⟨(internal_iff.mp a).1,inj,a⟩,lift_loss a u⟩

theorem endpoint_iff (E : (Site → V) → Prop) :
    survives E 3127 ↔ ∃ᶠ q in 𝓝 refPose,
      (legal Bond refPose E q ∧ tightens q) ∧ loses required q := by
  unfold survives
  rw [radius_iff continuous_table.continuousAt base (finite_singleton _) (by norm_num),
    ← survival,and_iff_right critical.1]
  simp only [contact_law]

theorem positive {r : ℝ} (h : 0 < r) (lt : r < 3127) :
    survives InternalCoordinates r := by
  exact (strictly_inside continuous_table.continuousAt base (finite_singleton _) h
    (fun t b i m => lt.trans_le (critical.1 t b i m))).mpr geometry

theorem upper {r : ℝ} (h : 0 < r) {E : (Site → V) → Prop} (a : survives E r) :
    r ≤ 3127 := by
  have d := ((radius_iff continuous_table.continuousAt base (finite_singleton _) h).mp a).1
  obtain ⟨t,b,i,m,e⟩ := critical.2
  exact (d t b i m).trans_eq e

theorem fixed_angles {r : ℝ} (h : 0 < r) :
    survives InternalCoordinates r ↔ r < 3127 := by
  refine ⟨fun a => (upper h a).lt_of_ne ?_,positive h⟩
  rintro rfl
  obtain ⟨_,⟨u,w⟩,_⟩ := ((endpoint_iff _).mp a).exists
  exact blocked u.2.2 w

assert_kernel_only lift_loss
assert_kernel_only geometry
assert_kernel_only endpoint_iff
assert_kernel_only positive
assert_kernel_only upper
assert_kernel_only fixed_angles
end Endpoint
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor
