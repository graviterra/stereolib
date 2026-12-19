import TetraStereo.Combinatorics.UniversalRingNetworkSensorTouch

/-!
# An exact noise test on the local realization space

For a fixed bank and positive error radius, only the readings exactly
one radius away from a cut can leave a geometric feasibility problem.
The noise is measured in the units of the supplied continuous readings.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Sensor
open HexagonStrip Filter Topology Set Equiv Recover Flex
noncomputable section
open SensorOrbit
variable {I J : Type} [Finite J] {R : J → J → Prop} {D : J → ℝ} {T : Set ℝ} {r : ℝ}

def clearance (R : J → J → Prop) (T : Set ℝ) (D : J → ℝ) (r : ℝ) :=
  ∀ t ∈ T, ∀ i, moved R i → r ≤ |D i - t|

def touching (R : J → J → Prop) (T : Set ℝ) (D : J → ℝ) (r : ℝ) (E : J → ℝ) :=
  ∀ t ∈ T, ∀ i, moved R i → inward (D i) (E i) r t

theorem local_radius (base : agrees R T D) (fin : T.Finite) (h : 0 < r) :
    ∀ᶠ E in 𝓝 D, safe R T r E ↔ clearance R T D r ∧ touching R T D r E := by
  have inside : ∀ᶠ E in 𝓝 D, Within E D r := by
    unfold Within
    rw [eventually_all]
    intro i
    have c : Continuous fun E : J → ℝ => |D i - E i| :=
      (continuous_const.sub (continuous_apply i)).abs
    exact (c.continuousAt (x := D)).eventually
      (ge_mem_nhds (by simpa using h : |D i - D i| < r))
  have a : ∀ᶠ E in 𝓝 D, ∀ t ∈ T, ∀ i, guards (D i) (E i) r t ↔
      r ≤ |D i - t| ∧ inward (D i) (E i) r t := by
    rw [eventually_all_finite fin]
    intro t _
    rw [eventually_all]
    intro i
    exact ((continuous_apply i).tendsto D).eventually (at_edge (D i) t h)
  filter_upwards [inside,a] with E v e
  rw [moved_iff base v h.le]
  constructor
  · intro w
    exact ⟨fun t b i m => ((e t b i).mp (w t b i m)).1,
      fun t b i m => ((e t b i).mp (w t b i m)).2⟩
  rintro ⟨gap,active⟩ t b i m
  exact (e t b i).mpr ⟨gap t b i m,active t b i m⟩

variable [Finite I] {A : (I → V) → Prop} {bond : I → I → Prop}
  {B : Set (Perm I)} {p : I → V} {read : (I → V) → J → ℝ}

def persists (bond : I → I → Prop) (p : I → V) (A : (I → V) → Prop)
    (B : Set (Perm I)) (read : (I → V) → J → ℝ)
    (R : J → J → Prop) (T : Set ℝ) (r : ℝ) :=
  ∃ᶠ q in 𝓝 p, (legal bond p A q ∧ safe R T r (read q)) ∧ loses B q

theorem radius_iff (ct : ContinuousAt read p) (base : agrees R T (read p))
    (fin : T.Finite) (h : 0 < r) :
    persists bond p A B read R T r ↔ clearance R T (read p) r ∧
      ∃ P ∈ (identities (germ bond p A (fun q => touching R T (read p) r (read q)))).minimalPrimes,
        Disjoint B (forced P) := by
  rw [← survival]
  have e := ct.eventually (local_radius base fin h)
  constructor
  · intro w
    obtain ⟨_,a,b⟩ := (Frequently.and_eventually w e).exists
    refine ⟨(b.mp a.1.2).1,?_⟩
    exact (Frequently.and_eventually w e).mono fun _ z =>
      ⟨⟨z.1.1.1,(z.2.mp z.1.1.2).2⟩,z.1.2⟩
  rintro ⟨gap,w⟩
  exact (w.and_eventually e).mono fun _ z =>
    ⟨⟨z.1.1.1,z.2.mpr ⟨gap,z.1.1.2⟩⟩,z.1.2⟩

theorem strictly_inside (ct : ContinuousAt read p) (base : agrees R T (read p))
    (fin : T.Finite) (h : 0 < r) (gap : ∀ t ∈ T, ∀ i, moved R i → r < |read p i-t|) :
    persists bond p A B read R T r ↔ ∃ᶠ q in 𝓝 p, legal bond p A q ∧ loses B q := by
  rw [radius_iff ct base fin h,← survival]
  refine ⟨fun w => w.2.mono fun _ a => ⟨a.1.1,a.2⟩,fun w => ?_⟩
  refine ⟨fun t b i m => (gap t b i m).le,w.mono fun q a => ⟨⟨a.1,?_⟩,a.2⟩⟩
  intro t b i m
  have d := gap t b i m
  rw [lt_abs] at d
  constructor <;> intro eq <;> exfalso <;> rcases d with d|d <;> linarith

assert_kernel_only local_radius
assert_kernel_only radius_iff
assert_kernel_only strictly_inside
end
end TetraStereo.Combinatorics.RingBoundary.Network.Sensor
