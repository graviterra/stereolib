import TetraStereo.Combinatorics.UniversalRingNetworkQuinolPlanar
import TetraStereo.Combinatorics.UniversalRingNetworkQuinolFrame
import TetraStereo.Combinatorics.UniversalRingNetworkLeafIdentify

/-!
# The exact failure criterion, including independent hydroxyl rotations

We recover the whole set of distance tables from internal coordinates.
Equal absolute heights characterize precisely those individual shapes
which cannot resolve all markings by themselves.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Filter Topology Set
open Universal.Choice.Orbit Equiv Recover Flex Role
noncomputable section

variable {X : Set (Table Site)} {y z : Arm} {E : Table Site}

theorem admissible_iff (q : Site → V) :
    InternalCoordinates q ↔ table q ∈ States := by
  rw [chemistry_iff]
  exact ⟨fun ⟨u,v,c,t⟩ => ⟨u,v,c,t.symm⟩, fun ⟨u,v,c,t⟩ => ⟨u,v,c,t.symm⟩⟩

theorem ordinary_heights (sub : X ⊆ States) (closed : Closed X) :
    OrdinaryIdentifies Bond refPose X ↔
      ∃ u v, Circle u v ∧ T u v ∈ X ∧ (v false)^2 ≠ (v true)^2 := by
  rw [ordinary_criterion sub closed]
  constructor
  · rintro ⟨E,e,b,d⟩
    obtain ⟨u,v,c,rfl⟩ := sub e
    exact ⟨u,v,c,e,fun eq => ((pair_iff c).mpr ((height_iff c).mpr eq)).elim b d⟩
  rintro ⟨u,v,c,e,ne⟩
  have a := mt ((pair_iff c).trans (height_iff c)).mp ne
  exact ⟨_,e,not_or.mp a⟩

theorem shape_sub (h : E ∈ States) : shape E ⊆ States := by
  rintro _ ⟨k,a,rfl⟩
  exact states_closed _ h _ a

theorem one_shape (c : Circle y z) :
    (OrdinaryIdentifies Bond refPose (shape (T y z)) ↔ (z false)^2 ≠ (z true)^2) ∧
    (JointIdentifies Bond refPose (shape (T y z)) ↔ (z false)^2 ≠ (z true)^2) := by
  have h := shape_sub (show T y z ∈ States from ⟨_,_,c,rfl⟩)
  have atSelf := shape_self (T y z)
  have eq := (pair_iff c).trans (height_iff c)
  have gain (ne : (z false)^2 ≠ (z true)^2) := not_or.mp (mt eq.mp ne)
  have step : OrdinaryIdentifies Bond refPose (shape (T y z)) →
      JointIdentifies Bond refPose (shape (T y z)) := by
    rw [ordinary_criterion h (shape_closed _),joint_criterion h (shape_closed _)]
    exact fun ⟨E,e,b,d⟩ => ⟨⟨E,e,b⟩,⟨E,e,d⟩⟩
  have no : JointIdentifies Bond refPose (shape (T y z)) → (z false)^2 ≠ (z true)^2 :=
    fun j e => single_fails (eq.mpr e) j
  have yes : (z false)^2 ≠ (z true)^2 → OrdinaryIdentifies Bond refPose (shape (T y z)) :=
    fun ne => (ordinary_criterion h (shape_closed _)).mpr ⟨_,atSelf,gain ne⟩
  exact ⟨⟨no ∘ step,yes⟩,⟨no,step ∘ yes⟩⟩

/-- Exact bond lengths alone permit ordinary recovery in every
neighbourhood of an injective placement of this graph. -/
theorem bonds_only {p : Site → V} (hp : Function.Injective p) {U : Set (Site → V)}
    (hu : U ∈ 𝓝 p) : OrdinaryIdentifies Bond p (available Bond p U) := by
  have l : Leaf Bond (false,tail) (false,oxy) := by unfold Leaf; decide
  exact l.identifies (by decide) hp hu Subset.rfl

assert_kernel_only admissible_iff
assert_kernel_only ordinary_heights
assert_kernel_only shape_sub
assert_kernel_only one_shape
assert_kernel_only bonds_only

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
