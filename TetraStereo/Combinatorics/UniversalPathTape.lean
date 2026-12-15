import TetraStereo.Combinatorics.UniversalPathStep
import TetraStereo.Combinatorics.UniversalPathReach

/-!
# Serial instructions, synchronous guarantees

A RAM instruction reads a fixed 24-entry block and two output slots,
tests the denominator, and inserts into missing slots only. Its output
denotes the updated indexed array. We never evaluate a chain of updates
as a sequence of nested lookups in the RAM semantics. During one pass
an inference can already use earlier writes. Consequently it covers
at least the corresponding simultaneous pass.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open Atlas HexagonCage.Runtime

variable {I : Type} [DecidableEq I]

def passM (O : Observations I) : List (Instruction I) → Meter (Observations I)
  | [] => unitOp O
  | h :: t => (unitOp (h.step O)).next fun T => passM T t

theorem passM_steps (O : Observations I) (qs : List (Instruction I)) :
    (passM O qs).steps = 2*qs.length+1 := by
  induction qs generalizing O with
  | nil => rfl
  | cons h t ih =>
    simp only [passM,unitOp,Meter.next,ih,List.length_cons]
    omega

theorem pass_extends (O : Observations I) (qs : List (Instruction I)) :
    Extends O (passM O qs).out := by
  induction qs generalizing O with
  | nil => exact fun _ _ _ e => e
  | cons h t ih => exact (h.extends_step O).trans (ih (h.step O))

theorem pass_iff (p : I → HexagonStrip.V) (O : Observations I) (qs : List (Instruction I)) :
    Instruction.Reads p (passM O qs).out ↔ Instruction.Reads p O := by
  induction qs generalizing O with
  | nil => rfl
  | cons h t ih => exact (ih (h.step O)).trans (h.step_iff O p)

theorem pass_known (O : Observations I) (qs : List (Instruction I)) (k : Instruction I)
    (mem : k ∈ qs) (ok : k.ready O = true) : Known (passM O qs).out k.x k.y := by
  induction qs generalizing O with
  | nil => contradiction
  | cons h t ih =>
    rcases List.mem_cons.mp mem with rfl|inside
    · exact (pass_extends (k.step O) t).known (k.step_known O ok)
    exact ih (h.step O) inside (k.ready_mono O (h.extends_step O) ok)

def roundsM (qs : List (Instruction I)) (O : Observations I) : ℕ → Meter (Observations I)
  | 0 => unitOp O
  | t+1 => (roundsM qs O t).next fun T => passM T qs

variable (qs : List (Instruction I)) (O : Observations I) (t : ℕ)

theorem roundsM_steps : (roundsM qs O t).steps = 1 + t*(2*qs.length+2) := by
  induction t with
  | zero => simp [roundsM,unitOp]
  | succ t ih => simp only [roundsM,Meter.next,ih,passM_steps]; ring

theorem rounds_extends : Extends O (roundsM qs O t).out := by
  induction t with
  | zero => exact fun _ _ _ e => e
  | succ t ih => exact ih.trans (pass_extends _ qs)

theorem rounds_iff (p : I → HexagonStrip.V) :
    Instruction.Reads p (roundsM qs O t).out ↔ Instruction.Reads p O := by
  induction t with
  | zero => rfl
  | succ t ih => exact (pass_iff p _ qs).trans ih

theorem rounds_feasible (cs : List (Constraint I)) :
    Feasible (roundsM qs O t).out cs ↔ Feasible O cs := by
  apply exists_congr
  intro D
  apply and_congr_right
  rintro ⟨p,matchD,_⟩
  simp only [← matchD]
  exact rounds_iff qs O t p

def Base (a b c d : I) :=
  let f : Four I := ⟨a,b,c,d⟩
  (∀ i ∈ f.sites, ∀ j ∈ f.sites, Present O i j) ∧
    mixed f f (zeroFill O) ≠ 0 ∧
    ∀ x y, (⟨x,y,f,f⟩ : Instruction I) ∈ qs

theorem parallel :
    Reach.Parallel (Known (roundsM qs O t).out) (Known (roundsM qs O (t+1)).out)
      (Base qs O) := by
  let T := (roundsM qs O t).out
  refine ⟨fun _ _ h => (pass_extends T qs).known h,?_⟩
  intro x y a b c d h inner l r
  obtain ⟨base,nz,mem⟩ := h
  let f : Four I := ⟨a,b,c,d⟩
  let k : Instruction I := ⟨x,y,f,f⟩
  apply pass_known T qs k (mem x y)
  apply (k.ready_iff T).mpr
  refine ⟨⟨fun i hi j hj => (inner i hi j hj).1,fun j hj => (l j hj).1,
    fun i hi => (r i hi).2⟩,?_⟩
  exact (mixed_stable (rounds_extends qs O t) f f base).symm ▸ nz

def Covered (E : I → I → Prop) :=
  (∀ i j, Reach.Near E 4 i j → Known O i j) ∧ ∀ x y, ∃ n v,
    n ≤ 3+2^t ∧ Reach.Walk E v n ∧ Reach.Bases (Base qs O) v n ∧ v 0 = x ∧ v n = y

theorem covers_all {E : I → I → Prop} (cov : Covered qs O t E) :
    ∀ x y, Present (roundsM qs O t).out x y := by
  intro x y
  obtain ⟨n,v,bound,walk,bases,rfl,rfl⟩ := cov.2 x y
  have close := Reach.rounds (P := fun i => Known (roundsM qs O i).out)
    (parallel qs O) (Reach.read_window cov.1 walk) bases t
  exact (close 0 n (by omega) le_rfl (by omega) (by omega)).1

assert_kernel_only passM_steps
assert_kernel_only pass_known
assert_kernel_only roundsM_steps
assert_kernel_only rounds_feasible
assert_kernel_only parallel
assert_kernel_only covers_all
end TetraStereo.Combinatorics.UniversalStereo.Path
