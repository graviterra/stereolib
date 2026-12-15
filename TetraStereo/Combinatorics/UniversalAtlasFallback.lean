import TetraStereo.Combinatorics.UniversalAtlasDecision
import TetraStereo.Combinatorics.UniversalAtlasFive
import TetraStereo.Combinatorics.UniversalMeterStereo

/-!
# Real completion of any partial squared-distance table

Observed entries are compiled as dot products of a displacement with
itself. Asymmetric or contradictory entries are retained. The fallback
uses real quantifier elimination, so irrational missing distances are
allowed. Its bound includes the actual formula-dependent work term.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip HexagonCage.Runtime Universal.Flip.Fan Universal
open scoped InnerProductSpace

variable {I : Type}

def Feasible (O : Observations I) (cs : List (Constraint I)) :=
  ∃ T, Global T cs ∧ ∀ i j d, O i j = some d → T i j = (d:ℝ)

theorem feasible_five (O : Observations I) (cs : List (Constraint I)) :
    Feasible O cs ↔ ∃ T, (∀ i j d, O i j = some d → T i j = (d:ℝ)) ∧
      ∃ b, Oriented T cs b 5 := by
  unfold Feasible
  exact exists_congr fun _ => and_comm.trans (and_congr_right' five_iff)

def addOne (O : Observations I) (i j : I) : List (Constraint I) :=
  match O i j with
  | none => []
  | some d => [.dot i j i (.exactly d)]

def rowM (xs : List I) (O : Observations I) (i : I) :=
  concatMap xs fun j => unitOp (addOne O i j)

def expandM (xs : List I) (O : Observations I) (cs : List (Constraint I)) :=
  append (unitOp cs) (concatMap xs (rowM xs O))

theorem expandM_iff {xs : List I} (full : ∀ i, i ∈ xs)
    (O : Observations I) (cs : List (Constraint I)) :
    (∃ p, Realizes (expandM xs O cs).out p) ↔ Feasible O cs := by
  have one (i j : I) (p : I → V) :
      (∀ c ∈ addOne O i j, c.Holds p) ↔
        ∀ d, O i j = some d → ‖p i-p j‖^2 = (d:ℝ) := by
    unfold addOne
    cases O i j <;> simp [Constraint.Holds]
  have all (p : I → V) : Realizes (expandM xs O cs).out p ↔
      Realizes cs p ∧ ∀ i j d, O i j = some d → ‖p i-p j‖^2 = (d:ℝ) := by
    simp only [Realizes,expandM,append,unitOp,concatMap,rowM,List.forall_mem_append,
      List.forall_mem_flatMap,full,forall_const,one,and_assoc]
  constructor
  · rintro ⟨p,h⟩
    obtain ⟨g,e⟩ := (all p).mp h
    exact ⟨_,⟨p,fun _ _ => rfl,g⟩,e⟩
  rintro ⟨T,⟨p,eq,ok⟩,obs⟩
  exact ⟨p,(all p).mpr ⟨ok,fun i j d e => (eq i j).trans (obs i j d e)⟩⟩

theorem expandM_steps (xs : List I) (O : Observations I) (cs : List (Constraint I)) :
    (expandM xs O cs).steps ≤ 4*xs.length^2 + 2*xs.length + cs.length + 3 := by
  have cell (i j : I) : (addOne O i j).length ≤ 1 := by
    unfold addOne
    cases O i j <;> simp
  have row (i) : (rowM xs O i).steps ≤ loop xs.length 2 :=
    cells_le le_rfl fun j _ => Nat.add_le_add_left (cell i j) 1
  have len (i) : (rowM xs O i).out.length ≤ xs.length := by
    simpa only [Nat.mul_one] using concat_length (xs := xs) le_rfl (cell i)
  have mat : (concatMap xs (rowM xs O)).steps ≤ loop xs.length (loop xs.length 2 + xs.length) :=
    cells_le le_rfl fun i _ => Nat.add_le_add (row i) (len i)
  simp only [expandM,append,unitOp]
  calc
    _ ≤ 1 + loop xs.length (loop xs.length 2 + xs.length) + cs.length + 1 := by omega
    _ = _ := by unfold loop; ring

variable {n : ℕ} (O : Observations (Fin n)) (cs : List (Constraint (Fin n)))

def fallbackM : Meter Bool :=
  (tipIndicesM n).next fun xs =>
    (expandM xs O cs).next (Work.stereoSolveM xs)

def fallbackCost :=
  4*n^2 + 3*n + cs.length + 6 +
    Work.stereoSolveCost (List.finRange n) (expandM (List.finRange n) O cs).out

theorem fallbackM_iff : (fallbackM O cs).out = true ↔ Feasible O cs := by
  simp only [fallbackM,Meter.next,tipIndicesM_out]
  exact (Work.stereoSolveM_spec _ _ List.mem_finRange).1.trans
    (expandM_iff List.mem_finRange O cs)

theorem fallbackM_steps : (fallbackM O cs).steps ≤ fallbackCost O cs := by
  have mat := expandM_steps (List.finRange n) O cs
  rw [List.length_finRange] at mat
  have solver := (Work.stereoSolveM_spec _ (expandM (List.finRange n) O cs).out
    List.mem_finRange).2
  simp only [fallbackM,Meter.next,tipIndicesM_out,tipIndicesM_steps,fallbackCost]
  omega

assert_kernel_only feasible_five
assert_kernel_only expandM_iff
assert_kernel_only expandM_steps
assert_kernel_only fallbackM_iff
assert_kernel_only fallbackM_steps
end TetraStereo.Combinatorics.UniversalStereo.Atlas
