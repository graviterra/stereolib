import TetraStereo.Combinatorics.UniversalRingNetworkSensorQuerySurvival
import TetraStereo.Combinatorics.UniversalRingNetworkSensorSurvival
import TetraStereo.Combinatorics.UniversalRingNetworkEightEmbedBall

/-!
# A Boolean decision for the placement-germ minimal-prime criterion

Registration converts closeness of distance tables to actual placements
inside any prescribed neighbourhood. The algebraic test uses identities
after restricting to the observations, before deleting symmetric states.
The executable formulation needs no prime decomposition.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
open Equiv Set HexagonStrip Universal UniversalStereo Universal.Choice.Orbit
open Universal.Energy.Scale Recover

variable {I : Type}
open SensorOrbit Filter Topology
open TetraStereo.Combinatorics.RingBoundary.Network.Sensor

variable [Fintype I]

theorem transfer (X : Set (Table I)) (h : ∀ E ∈ X, ∃ q : I → V, table q = E)
    (p : I → V) : table p ∈ closure X ↔ ∃ᶠ q in 𝓝 p, table q ∈ X := by
  constructor
  · intro a
    apply frequently_iff.mpr
    intro U u
    obtain ⟨δ,pos,reg⟩ : ∃ δ : ℝ, 0 < δ ∧
        ∀ q : I → V, table q ∈ Metric.ball (table p) δ → ∃ t ∈ U, table t = table q := by
      cases isEmpty_or_nonempty I with
      | inl e => exact ⟨1, one_pos, fun _ _ =>
          ⟨p,mem_of_mem_nhds u,funext fun i => (e.false i.1).elim⟩⟩
      | inr e => exact registration_window e.some u
    obtain ⟨E,x,d⟩ := Metric.mem_closure_iff.mp a δ pos
    obtain ⟨q,rfl⟩ := h E x
    obtain ⟨t,y,eq⟩ := reg q (Metric.mem_ball.mpr ((dist_comm _ _).trans_lt d))
    exact ⟨t,y,eq.symm ▸ x⟩
  exact fun a => mem_closure_iff_frequently.mpr ((continuous_table.tendsto p).frequently a)

variable (bond : I → I → Prop) (extra : Formula (I × I)) (bank : List ℚ) (r : ℚ)

def reports (p q : I → V) :=
  ∀ F, Within (table q) F (r : ℝ) → ∀ g, candidate bond g →
    seen bank (table p) g → seen bank F g

omit [Fintype I] in
private theorem realize (q : I → V) (D : Table I) :
    table q ∈ feasible bond D extra ↔
      Function.Injective q ∧ (∀ i j, bond i j → table q (i,j) = D (i,j)) ∧
      extra.Holds (table q) := by
  constructor
  · rintro ⟨⟨u,hu,e⟩,a,b⟩
    obtain ⟨f,h⟩ := (UniversalStereo.Path.motion_iff (p := u) (q := q)).mp fun i j => congrFun e (i,j)
    exact ⟨fun i j k => hu (f.injective ((h i).trans (k.trans (h j).symm))),a,b⟩
  exact fun h => ⟨⟨q,h.1,rfl⟩,h.2⟩

theorem place_iff (p : I → V) :
    table p ∈ closure (survivors bond (table p) extra bank r) ↔
      ∃ᶠ q in 𝓝 p, (legal bond p (fun z => extra.Holds (table z)) q ∧
        reports bond bank r p q) ∧ loses {g | candidate bond g} q := by
  have h : ∀ E ∈ survivors bond (table p) extra bank r, ∃ q : I → V, table q = E :=
    fun _ e => ⟨e.1.1.choose,e.1.1.choose_spec.2⟩
  rw [transfer _ h]
  simp only [survivors, mem_setOf_eq, realize bond extra, legal, Flex.Locked,
    loses, reports, and_assoc, and_left_comm, and_comm]

theorem executable_iff [DecidableEq I] [DecidableRel bond]
    (atoms : List I) (full : ∀ i, i ∈ atoms) (hr : 0 ≤ r) (D : I × I → ℚ)
    (p : I → V) (hd : (fun ij => (D ij : ℝ)) = table p) :
    survivalCheck atoms bond extra bank r D = true ↔
      (table p ∈ feasible bond (table p) extra ∧ ∃ g, candidate bond g ∧ Preserved (table p) g) ∧
      ∃ P ∈ (identities (germ bond p (fun z => extra.Holds (table z))
        (reports bond bank r p))).minimalPrimes, Disjoint {g | candidate bond g} (forced P) := by
  rw [survivalCheck_iff atoms bond extra bank r full hr]
  dsimp only
  rw [hd,place_iff,survival]

assert_kernel_only transfer
assert_kernel_only place_iff
assert_kernel_only executable_iff
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
