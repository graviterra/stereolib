import TetraStereo.Combinatorics.UniversalEnergyHinge

/-!
# A four-cycle reversing beside a movable point

The first three vertices are fixed as in Energy.Hinge. The fourth
vertex is (0,y,z) on the unit semicircle y ≤ 0. The extra point
(0,-2-d,0) has nonnegative displacement d and quadratic penalty d².
Only its clearance from the fourth vertex is constrained. This is an
idealized dimensionless model with no empirical force-field claim.
-/

namespace TetraStereo.Combinatorics.Universal.Cell.Obstacle

open Energy HexagonStrip Set
open scoped InnerProductSpace

abbrev Axis := Option Bool
abbrev Config := Axis → ℝ

def vars : List Axis := [some false,some true,none]
theorem full : ∀ i : Axis, i ∈ vars := by
  rintro (_|(_|_)) <;> decide

def fromRing {R : Type} (p : Bool → R) (d : R) : Axis → R
  | none => d
  | some i => p i

def start := fromRing Hinge.start 0
def finish := fromRing Hinge.finish 0
def project (q : Config) : Hinge.State := fun i => q (some i)
def shift (q : Config) := q none

theorem project_start : project (realPoint start) = realPoint Hinge.start := rfl
theorem project_finish : project (realPoint finish) = realPoint Hinge.finish := rfl

theorem continuous_project : Continuous project :=
  continuous_pi fun i => continuous_apply (some i)

theorem continuous_shift : Continuous shift := continuous_apply none

noncomputable def centre (d : ℝ) : V := !₂[0,-2-d,0]
noncomputable def gap (p : Hinge.State) (d : ℝ) := ‖Hinge.D p - centre d‖^2

theorem gap_eq (p : Hinge.State) (d : ℝ) :
    gap p d = (2+p false+d)^2 + (p true)^2 := by
  rw [gap,← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ,Hinge.D,centre]
  ring

theorem gap_identity {p : Hinge.State} (hp : p ∈ region Hinge.hard Hinge.strain) (d : ℝ) :
    gap p d = (1+d)^2 + (4+2*d)*(1+p false) := by
  rw [gap_eq]
  linarith only [((Hinge.feasible p).mp hp).1]

theorem offset_nonneg {p : Hinge.State} (hp : p ∈ region Hinge.hard Hinge.strain) :
    0 ≤ 1+p false := by
  nlinarith [((Hinge.feasible p).mp hp).1,sq_nonneg (p true)]

theorem clearance {p : Hinge.State} (hp : p ∈ region Hinge.hard Hinge.strain)
    {d : ℝ} (hd : 0 ≤ d) : 1 ≤ gap p d := by
  rw [gap_identity hp]
  nlinarith [mul_nonneg (show 0 ≤ 4+2*d by linarith) (offset_nonneg hp)]

theorem gap_flat (d : ℝ) : gap Hinge.flat d = (1+d)^2 := by
  norm_num [gap_eq,Hinge.flat]

theorem gap_ends :
    gap (realPoint Hinge.start) 0 = 13/5 ∧ gap (realPoint Hinge.finish) 0 = 13/5 := by
  norm_num [gap_eq,realPoint,Hinge.start,Hinge.finish]

/-- The single excluded contact is the flat ring with the obstacle at rest. -/
theorem contact_iff {p : Hinge.State} (hp : p ∈ region Hinge.hard Hinge.strain)
    {d : ℝ} (hd : 0 ≤ d) : gap p d = 1 ↔ p = Hinge.flat ∧ d = 0 := by
  constructor
  · intro h
    rw [gap_identity hp] at h
    have hd0 : d = 0 := by
      nlinarith [mul_nonneg (show 0 ≤ 4+2*d by linarith) (offset_nonneg hp)]
    subst d
    have hy : p false = -1 := by linarith
    have hz : p true = 0 := by
      have eq := ((Hinge.feasible p).mp hp).1
      rw [hy] at eq
      nlinarith
    exact ⟨Hinge.saddle hp hz,rfl⟩
  rintro ⟨rfl,rfl⟩
  norm_num [gap_flat]

/-- At every point of a motion, check the original ring, nonnegative
displacement, the chosen contact rule, and total energy. -/
def space (rule : Hinge.State → ℝ → Prop) (a : ℝ) : Set Config :=
  {q | project q ∈ region Hinge.hard Hinge.strain ∧ 0 ≤ shift q ∧
    rule (project q) (shift q) ∧ Hinge.strain.val (project q) + shift q ^ 2 ≤ a}

def Motion (rule : Hinge.State → ℝ → Prop) (a : ℝ) :=
  JoinedIn (space rule a) (realPoint start) (realPoint finish)

theorem at_start {rule : Hinge.State → ℝ → Prop} {a : ℝ} (h : Motion rule a) :
    rule (realPoint Hinge.start) 0 := by
  have h0 : shift (realPoint start) = 0 := Rat.cast_zero
  have t := (JoinedIn.source_mem h).2.2.1
  rwa [project_start,h0] at t

theorem at_flat {rule : Hinge.State → ℝ → Prop} {a : ℝ} (h : Motion rule a) :
    ∃ d : ℝ, 0 ≤ d ∧ rule Hinge.flat d ∧ 4 + d^2 ≤ a := by
  obtain ⟨γ,hγ⟩ := h
  obtain ⟨t,ht⟩ := Hinge.unavoidable (γ.map continuous_project) (fun t => (hγ t).1)
  change project (γ t) = Hinge.flat at ht
  have step := (hγ t).2
  rw [ht,Hinge.flat_energy] at step
  exact ⟨_,step⟩

/-- Lift the known ring path by a continuous displacement law. -/
theorem lift {rule : Hinge.State → ℝ → Prop} {a : ℝ}
    (f : Hinge.State → ℝ) (hf : Continuous f)
    (s : f (realPoint Hinge.start) = 0) (e : f (realPoint Hinge.finish) = 0)
    (admissible : ∀ p ∈ below Hinge.hard Hinge.strain 4,
      0 ≤ f p ∧ rule p (f p) ∧ Hinge.strain.val p + (f p)^2 ≤ a) :
    Motion rule a := by
  let g (p : Hinge.State) : Config := fromRing p (f p)
  have hg : Continuous g := by
    apply continuous_pi
    rintro (_|i)
    · exact hf
    exact continuous_apply i
  have hs : g (realPoint Hinge.start) = realPoint start := by
    funext i
    cases i
    · exact s.trans Rat.cast_zero.symm
    rfl
  have he : g (realPoint Hinge.finish) = realPoint finish := by
    funext i
    cases i
    · exact e.trans Rat.cast_zero.symm
    rfl
  rw [Motion,← hs,← he]
  exact ⟨Hinge.reversal.map hg,fun t =>
    ⟨(Hinge.reversal_bound t).1,admissible _ (Hinge.reversal_bound t)⟩⟩

assert_kernel_only gap_eq
assert_kernel_only gap_identity
assert_kernel_only contact_iff
assert_kernel_only at_start
assert_kernel_only at_flat
assert_kernel_only lift

end TetraStereo.Combinatorics.Universal.Cell.Obstacle
