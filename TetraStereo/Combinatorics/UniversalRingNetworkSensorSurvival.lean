import TetraStereo.Combinatorics.UniversalRingNetworkSensorKernel
import TetraStereo.Combinatorics.UniversalRingNetworkLeaf

/-!
# Arbitrary rings, observations and exact fixed lengths

W is a predicate on a whole placement. It may demand a chosen group
of observational symmetries, exactly the original observation, a
prescribed observation stabilizer, or resistance to readout error.
A models other admissibility requirements, including angular ones.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
variable {I : Type} {bond : I → I → Prop} {p : I → V}
  {A W : (I → V) → Prop} {B : Set (Perm I)}

def legal (bond : I → I → Prop) (p : I → V) (A : (I → V) → Prop) (q : I → V) :=
  Locked bond p q ∧ Function.Injective q ∧ A q

def loses (B : Set (Perm I)) (q : I → V) := ∀ g ∈ B, ¬ Preserved (table q) g

def germ (bond : I → I → Prop) (p : I → V) (A W : (I → V) → Prop) : Filter (Table I) :=
  Filter.map table (𝓝 p ⊓ 𝓟 {q | legal bond p A q ∧ W q})

def patch (C W : (I → V) → Prop) (q : I → V) :=
  ∀ᶠ r in 𝓝 q, C r → W r

theorem in_germ (f : Table I → Prop) :
    (∃ᶠ E in germ bond p A W, f E) ↔
      ∃ᶠ q in 𝓝 p, (legal bond p A q ∧ W q) ∧ f (table q) := by
  rw [germ,frequently_map,frequently_inf_principal]
  rfl

variable [Finite I]

theorem survival (bond : I → I → Prop) (p : I → V)
    (A W : (I → V) → Prop) (B : Set (Perm I)) :
    (∃ᶠ q in 𝓝 p, (legal bond p A q ∧ W q) ∧ loses B q) ↔
      ∃ P ∈ (identities (germ bond p A W)).minimalPrimes, Disjoint B (forced P) :=
  (in_germ (fun E => ∀ g ∈ B, ¬ Preserved E g)).symm.trans (criterion _ _)

theorem loss_open (h : loses B p) : ∀ᶠ q in 𝓝 p, loses B q := by
  classical
  unfold loses
  rw [eventually_all]
  intro g
  by_cases e : g ∈ B
  · have z := mt (relabel_iff _ _).mp (h _ e)
    have op := (isClosed_eq ((relabel_cont g).comp continuous_table) continuous_table).isOpen_compl
    have k : ∀ᶠ q in 𝓝 p, relabel g (table q) ≠ table q := op.mem_nhds z
    exact k.mono fun _ ne _ a => ne ((relabel_iff _ _).mpr a)
  exact Eventually.of_forall fun _ a => (e a).elim

/-- Relatively open regions of simultaneous loss and retention occur
arbitrarily near the centre precisely when the same prime test holds
on the relative interior of the observation condition. -/
theorem robust_survival (bond : I → I → Prop) (p : I → V)
    (A W : (I → V) → Prop) (B : Set (Perm I)) :
    (∃ᶠ q in 𝓝 p, legal bond p A q ∧
      patch (legal bond p A) (fun r => W r ∧ loses B r) q) ↔
    ∃ P ∈ (identities (germ bond p A (patch (legal bond p A) W))).minimalPrimes,
      Disjoint B (forced P) := by
  rw [← survival]
  constructor
  · intro h
    exact h.mono fun _ a =>
      ⟨⟨a.1,Eventually.mono a.2 fun _ w b => (w b).1⟩,(a.2.self_of_nhds a.1).2⟩
  intro h
  exact h.mono fun _ a => ⟨a.1.1,
    ((Eventually.and a.1.2 (loss_open a.2))).mono fun _ w b => ⟨w.1 b,w.2⟩⟩

/-- Stable observations do not alter the local feasibility test. -/
theorem stable_survival (h : patch (legal bond p A) W p) :
    (∃ᶠ q in 𝓝 p, legal bond p A q ∧
      patch (legal bond p A) (fun r => W r ∧ loses B r) q) ↔
    (∃ᶠ q in 𝓝 p, legal bond p A q ∧ loses B q) := by
  constructor
  · intro z
    exact z.mono fun _ a => ⟨a.1,(a.2.self_of_nhds a.1).2⟩
  intro z
  rw [robust_survival,← survival]
  exact (z.and_eventually h.eventually_nhds).mono fun _ a => ⟨⟨a.1.1,a.2⟩,a.1.2⟩

/-- For all pair-valued observations, including discontinuous sensors.
No assumed group order or named generators are needed. -/
def observed {Y : Type} (read : (I → V) → I × I → Y) (p : I → V) : Set (Perm I) :=
  {g | ∀ i j, read p (g i,g j) = read p (i,j)}

def support (bond : I → I → Prop) : Set (Perm I) :=
  {g | ∀ i j, bond (g i) (g j) ↔ bond i j}

def retained {Y : Type} (bond : I → I → Prop) (read : (I → V) → I × I → Y)
    (p q : I → V) := support bond ∩ observed read p ⊆ observed read q

theorem entire_group {Y : Type} (bond : I → I → Prop) (read : (I → V) → I × I → Y)
    (p : I → V) (A : (I → V) → Prop) :
    (∃ᶠ q in 𝓝 p, (legal bond p A q ∧ retained bond read p q) ∧
      ∀ g ∈ support bond, Preserved (table q) g → g = 1) ↔
    ∃ P ∈ (identities (germ bond p A (retained bond read p))).minimalPrimes,
      ∀ g ∈ support bond, g ∈ forced P → g = 1 := by
  have t := survival bond p A (retained bond read p) (support bond \ {1})
  have remove (S : Set (Perm I)) :
      Disjoint (support bond \ {1}) S ↔ ∀ g ∈ support bond, g ∈ S → g = 1 := by
    rw [Set.disjoint_left]
    exact ⟨fun h g a b => Classical.byContradiction fun n => h ⟨a,n⟩ b,
      fun h _ a b => a.2 (h _ a.1 b)⟩
  have w (q) : loses (support bond \ {1}) q ↔
      ∀ g ∈ support bond, Preserved (table q) g → g = 1 :=
    (show loses (support bond \ {1}) q ↔ Disjoint (support bond \ {1}) (mask (table q)) from
      Set.disjoint_left.symm).trans (remove _)
  simpa only [w,remove] using t

assert_kernel_only in_germ
assert_kernel_only survival
assert_kernel_only loss_open
assert_kernel_only robust_survival
assert_kernel_only stable_survival
assert_kernel_only entire_group
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor
