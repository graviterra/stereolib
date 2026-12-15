import TetraStereo.Combinatorics.UniversalEnergyHingeModel
import TetraStereo.Combinatorics.UniversalStereo

/-!
# A spatial four-membered ring with an exactly proved angular barrier

Fix A, B and C as below. All four edge lengths are √2. The half-space
D₁ ≤ 0 excludes coincidence of D with B. Only D may move. Recovering
its two free coordinates gives an exact continuous correspondence with
the semicircle decision problem, including the entire closed sublevel
at each threshold. The potential is a toy model, not a force field.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.Hinge

open HexagonStrip UniversalStereo Set
open scoped InnerProductSpace

noncomputable section

def A : V := !₂[-1,0,0]
def B : V := !₂[0,1,0]
def C : V := !₂[1,0,0]
def D (p : State) : V := !₂[0,p false,p true]

def projectD (d : V) : State := fun b => if b then d 2 else d 1

theorem projectD_D (p : State) : projectD (D p) = p := by
  funext b
  cases b <;> simp [projectD,D]

theorem continuous_D : Continuous D := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_apply false
  exact continuous_apply true

theorem continuous_projectD : Continuous projectD := by
  apply continuous_pi
  intro b
  cases b
  · exact PiLp.continuous_apply 2 _ 1
  exact PiLp.continuous_apply 2 _ 2

def Ring (d : V) : Prop :=
  ‖B-A‖^2 = 2 ∧ ‖C-B‖^2 = 2 ∧ ‖d-C‖^2 = 2 ∧ ‖d-A‖^2 = 2 ∧ d 1 ≤ 0

private theorem normXYZ (d : V) : ‖d‖^2 = (d 0)^2 + (d 1)^2 + (d 2)^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ]
  ring

theorem edges {p : State} (hp : p ∈ region hard strain) : Ring (D p) := by
  obtain ⟨eq,neg⟩ := (feasible p).mp hp
  refine ⟨?_,?_,?_,?_,neg⟩ <;> simp [normXYZ,A,B,C,D] <;> linarith only [eq]

/-- Solving the two sphere equations forces the first coordinate of D
to vanish. The semicircle therefore misses no feasible positions. -/
theorem recover {d : V} (hd : Ring d) : projectD d ∈ region hard strain ∧ D (projectD d) = d := by
  obtain ⟨_,_,hc,ha,hn⟩ := hd
  simp [normXYZ,A,C] at hc ha
  have zero : d 0 = 0 := by linarith only [hc,ha]
  constructor
  · rw [feasible]
    refine ⟨?_,hn⟩
    change d 1 ^ 2 + d 2 ^ 2 = 1
    rw [zero] at hc
    norm_num at hc
    linarith only [hc]
  ext i
  fin_cases i <;> simp [D,projectD,zero]

/-- The two pairs of opposite closed segments are disjoint everywhere,
including on the flat configuration at the barrier. -/
theorem embedded {d : V} (hd : Ring d) :
    Separated A B C d ∧ Separated B C d A := by
  obtain ⟨hp,e⟩ := recover hd
  have neg := ((feasible _).mp hp).2
  rw [← e]
  constructor
  · rintro s t ⟨_,hs⟩ ⟨_,ht⟩ eq
    have left := congrArg (fun u : V => u 0) eq
    have up := congrArg (fun u : V => u 1) eq
    simp [A,B,C,D] at left up
    rw [show s = 1 by linarith,show t = 1 by linarith] at up
    linarith
  rintro s t ⟨hs,_⟩ ⟨ht,_⟩ eq
  have left := congrArg (fun u : V => u 0) eq
  have up := congrArg (fun u : V => u 1) eq
  simp [A,B,C,D] at left up
  rw [show s = 0 by linarith,show t = 0 by linarith] at up
  linarith

def angular (d : V) : ℝ := (5 * ⟪B-A,d-A⟫_ℝ - 2)^2

theorem angular_eq (p : State) : angular (D p) = strain.val p := by
  simp [angular,A,B,D,PiLp.inner_apply,Fin.sum_univ_succ,strain_eval]
  ring

theorem determinant (p : State) : det (B-A) (C-A) (D p-A) = -2*p true := by
  simp [A,B,C,D,det]
  left
  ring

theorem volumes :
    det (B-A) (C-A) (D (realPoint start)-A) = 8/5 ∧
    det (B-A) (C-A) (D flat-A) = 0 ∧
    det (B-A) (C-A) (D (realPoint finish)-A) = -8/5 := by
  norm_num [determinant,flat,realPoint,start,finish]

def space (a : ℝ) := {d | Ring d ∧ angular d ≤ a}

theorem spatial_iff (a : ℝ) :
    JoinedIn (space a) (D (realPoint start)) (D (realPoint finish)) ↔
      JoinedIn (below hard strain a) (realPoint start) (realPoint finish) := by
  constructor
  · rintro ⟨γ,hγ⟩
    have res : JoinedIn (below hard strain a) (projectD (D (realPoint start)))
        (projectD (D (realPoint finish))) := by
      refine ⟨γ.map continuous_projectD,fun t => ?_⟩
      obtain ⟨hp,eq⟩ := recover (hγ t).1
      refine ⟨hp,?_⟩
      change strain.val (projectD (γ t)) ≤ a
      rw [← angular_eq,eq]
      exact (hγ t).2
    simpa only [projectD_D] using res
  rintro ⟨γ,hγ⟩
  refine ⟨γ.map continuous_D,fun t => ⟨edges (hγ t).1,?_⟩⟩
  change angular (D (γ t)) ≤ a
  rw [angular_eq]
  exact (hγ t).2

theorem spatial_barrier (a : ℝ) :
    JoinedIn (space a) (D (realPoint start)) (D (realPoint finish)) ↔ 4 ≤ a :=
  (spatial_iff a).trans (barrier a)

/-- Connect the executable exact path test to actual Cartesian paths.
This uses the proved correctness theorem instead of evaluating the large
quantifier-elimination expression. -/
theorem spatial_decision (a : ℚ) (ha : 0 ≤ a) :
    decidePath a = true ↔ JoinedIn (space a) (D (realPoint start)) (D (realPoint finish)) := by
  rw [decision a ha,spatial_barrier]
  norm_cast

assert_kernel_only edges
assert_kernel_only recover
assert_kernel_only embedded
assert_kernel_only angular_eq
assert_kernel_only volumes
assert_kernel_only spatial_barrier
assert_kernel_only spatial_decision

end

end TetraStereo.Combinatorics.Universal.Energy.Hinge
