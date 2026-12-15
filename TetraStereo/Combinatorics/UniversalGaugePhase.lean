import TetraStereo.Combinatorics.UniversalGaugeTripodColor

/-! # Two torsions and three named phases about the same methyl axis

A half turn about the parent axis reverses the transverse component of
every C–H direction. Relabeling the resulting tripod gives the intermediate
phase at 60 degrees between the 0 and 120 degree arms of the first tripod.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

def blade (b : Bool) (c : Color) : V :=
  if b then (-2/3:ℝ) • top - ray c else ray c

def turned (b : Bool) : Branch → V
  | none => top
  | some c => blade b c

theorem turned_dot (b : Bool) (a c : Branch) :
    ⟪turned b a,turned b c⟫_ℝ = ⟪axis a,axis c⟫_ℝ := by
  have tt : ⟪top,top⟫_ℝ = 3 := (real_inner_self_eq_norm_sq _).trans (axis_sq none)
  have tr (j : Color) : ⟪top,ray j⟫_ℝ = -1 := axis_dot (by simp : none ≠ some j)
  have rt (j : Color) : ⟪ray j,top⟫_ℝ = -1 := axis_dot (by simp : some j ≠ none)
  cases b
  · cases a <;> cases c <;> rfl
  cases a <;> cases c <;>
    simp only [if_true,turned,axis,blade,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,tr,rt,tt] <;> ring

theorem turned_sq (b : Bool) (a : Branch) : ‖turned b a‖^2 = 3 := by
  rw [← real_inner_self_eq_norm_sq,turned_dot,real_inner_self_eq_norm_sq,axis_sq]

theorem turned_bend {ρ : ℝ} (positive : 0 < ρ) (b : Bool) {a c : Branch} (ne : a ≠ c) :
    Bend (.exactly (-1/3)) (scale ρ a • turned b a) (scale ρ c • turned b c) := by
  have e (j : Branch) : ‖turned b j‖ = ‖axis j‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ((turned_sq b j).trans (axis_sq j).symm)
  simpa only [Bend,norm_smul,real_inner_smul_left,real_inner_smul_right,e,turned_dot,
    terminal,add_sub_cancel_left] using tetra positive 2 0 ne

abbrev Stage := Fin 4

def shift : Stage → Color
  | 0 => 0
  | 1 => 2
  | 2 => 2
  | 3 => 1

def twist : Stage → Bool
  | 0 => false
  | 1 => true
  | 2 => true
  | 3 => false

def source (ρ : ℝ) (i : ℕ) (s : Stage) (c : Color) :=
  center 2 i + ρ • blade (twist s) (c + shift s)

def start (ρ : ℝ) (i : ℕ) (s : Stage) := source ρ i s 0

/-- Squared transverse contributions in the reference frame. -/
def weight : Stage → Stage → ℝ
  | 0,1 => 8/3
  | 1,2 => 0
  | 2,3 => 8/3
  | 0,3 => 8
  | _,_ => 0

def Allowed (s t : Stage) : Prop :=
  (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 2) ∨ (s = 2 ∧ t = 3) ∨ (s = 0 ∧ t = 3)

theorem start_sq (ρ : ℝ) (i j : ℕ) {s t : Stage} (h : Allowed s t) :
    ‖start ρ i s - start ρ j t‖^2 = base 2 i j + weight s t * ρ^2 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three] <;>
    norm_num [start,source,shift,twist,blade,center,top,ray,weight,base,
      Matrix.cons_val_two] <;> ring

def delta (c d : Color) : ℝ := if c = d then 0 else 8

theorem tip_sq (ρ : ℝ) (i j : ℕ) (c d : Color) :
    ‖tip 2 ρ i c - tip 2 ρ j d‖^2 = base 2 i j + delta c d * ρ^2 := by
  rw [reading,delta]
  split <;> simp

/-- The short edges of the phase chain copy a label. Its ends test inequality. -/
def Correct (s t : Stage) (c d : Color) : Prop := (c ≠ d ↔ s = 0 ∧ t = 3)

theorem phase_gap {s t : Stage} (h : Allowed s t) (c d : Color) :
    (Correct s t c d ∧ |weight s t - delta c d| ≤ 8/3) ∨
    (¬ Correct s t c d ∧ 16/3 ≤ |weight s t - delta c d|) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    by_cases e : c = d <;> norm_num [Correct,weight,delta,e,Fin.ext_iff]

assert_kernel_only turned_dot
assert_kernel_only turned_sq
assert_kernel_only turned_bend
assert_kernel_only start_sq
assert_kernel_only tip_sq
assert_kernel_only phase_gap
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
