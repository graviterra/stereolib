import TetraStereo.Combinatorics.UniversalRingNetworkSensorLimit
import TetraStereo.Combinatorics.UniversalRingNetworkSensorDecode
import TetraStereo.Combinatorics.UniversalRingNetworkSensorQueryPrunedHydro
import TetraStereo.Combinatorics.UniversalRingNetworkQuinolTilt

/-!
# The first limiting contacts at the symmetric hydroquinone reference

This uses all ordered squared distances. Length units are 0.01 Å.
The near side of the cutoff 84100 is limited by exactly four
hydroxyl-H to aromatic-C pairs and the reverse ordered pairs.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open Quinol Quinol.Role SensorOrbit
namespace Endpoint

def R := shift (K : Set (Perm Site))
def bank : Set ℝ := {84100}
def required := needed Bond refPose

def lateral (x : Site × Site) : Prop :=
  ∃ s b : Bool, x = ((s,tail),(s,flank b)) ∨ x = ((s,flank b),(s,tail))

instance (x : Site × Site) : Decidable (lateral x) := by unfold lateral; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1100000 in
theorem inventory (x : Site × Site) :
    (table refPose x < 80973 ∨ 87227 < table refPose x) ∨
    (table refPose x = 80973 ∧ lateral x) := by
  have v : ∀ i j, let y : Site × Site := (i,j); (SensorQuery.Hydro.reference y < 80973 ∨
      87227 < SensorQuery.Hydro.reference y) ∨
      (SensorQuery.Hydro.reference y = 80973 ∧ lateral y) := by decide
  obtain ⟨i,j⟩ := x
  rw [← SensorQuery.Hydro.reference_eq]
  dsimp only
  have u := v i j
  dsimp only at u
  exact_mod_cast u

theorem base : agrees R bank (table refPose) := by
  rintro t _ ⟨i,j⟩ _ ⟨g,k,rfl⟩
  change table refPose (i,j) < t ↔ table refPose (g i,g j) < t
  rw [k.2 i j]

theorem active (s b : Bool) : moved R ((s,tail),(s,flank b)) := by
  refine ⟨((s,tail),(s,flank (!b))),?_,.inl ⟨A,(candidates_iff A).mpr (.inr (.inl rfl)),rfl⟩⟩
  cases b <;> simp

theorem at_limit (s b : Bool) : table refPose ((s,tail),(s,flank b)) = 80973 := by
  rw [← SensorQuery.Hydro.reference_eq]
  have v : ∀ i j, SensorQuery.Hydro.reference ((i,tail),(i,flank j)) = 80973 := by decide
  dsimp only
  exact_mod_cast v s b

theorem critical : Critical R bank (table refPose) 3127 := by
  refine ⟨?_,84100,rfl,_,active true true,by rw [at_limit]; norm_num⟩
  intro t b x _
  have e : t = 84100 := b
  subst t
  rw [le_abs]
  rcases inventory x with (lt|gt)|⟨u,_⟩
  · right; linarith
  · left; linarith
  right; linarith

def tightens (q : Site → V) :=
  ∀ s b, table q ((s,tail),(s,flank b)) < 80973

theorem contact_law (q : Site → V) :
    touching R bank (table refPose) 3127 (table q) ↔ tightens q := by
  constructor
  · intro a s b
    have u := a 84100 rfl _ (active s b)
    rw [at_limit] at u
    exact u.1 (by norm_num)
  intro h t m x _
  have e : t = 84100 := m
  subst t
  rcases inventory x with (lt|gt)|⟨u,⟨s,b,rfl|rfl⟩⟩
  · constructor <;> intro <;> exfalso <;> linarith
  · constructor <;> intro <;> exfalso <;> linarith
  · rw [u]
    exact ⟨fun _ => h s b,fun a => by norm_num at a⟩
  rw [u]
  refine ⟨fun _ => ?_,fun a => by norm_num at a⟩
  simpa only [table,norm_sub_rev (q (s,tail)) (q (s,flank b))] using h s b

theorem conserved {q : Site → V} (h : InternalCoordinates q) (s : Bool) :
    table q ((s,tail),(s,flank false)) + table q ((s,tail),(s,flank true)) = 161946 := by
  obtain ⟨y,z,c,e⟩ := chemistry_iff.mp h
  rw [e,coord,coord]
  cases s <;> norm_num [axis,signZ,along,across,offset,show flank true ≠ tail by decide,
    show flank false ≠ tail by decide] <;>
    linarith only [c false,c true,Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]

theorem blocked {q : Site → V} (h : InternalCoordinates q) : ¬ tightens q := by
  intro a
  linarith only [conserved h false,a false false,a false true]

assert_kernel_only inventory
assert_kernel_only base
assert_kernel_only active
assert_kernel_only at_limit
assert_kernel_only critical
assert_kernel_only contact_law
assert_kernel_only conserved
assert_kernel_only blocked
end Endpoint
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor
