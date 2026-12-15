import TetraStereo.Combinatorics.HexagonRuntimeMeter
import TetraStereo.Combinatorics.HexagonCageAlgorithm

/-!
# Finite tuple costs for girth, third arms and forced bits

Each local graph predicate contains only a fixed number of edge queries
and label comparisons. Existential search enumerates both labels of a
third arm and all three additional labels of a two-bond overlap.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime

def impliesM (a b : Meter Bool) := a.both b (fun x y => !x || y)

theorem impliesM_out (a b : Meter Bool) :
    (impliesM a b).out = true ↔ (a.out = true → b.out = true) := by
  simp only [impliesM,Meter.both]
  cases a.out <;> simp

variable {I : Type} [Fintype I] [DecidableEq I] (G : I → I → Prop) [DecidableRel G]

def girthM :=
  (every I fun i => unitOp (decide (¬ G i i))).and
  (every I fun x => every I fun a => every I fun u => every I fun c =>
    impliesM (unitOp (decide (G x a ∧ G a u ∧ G u c ∧ x ≠ u ∧ a ≠ c)))
      ((unitOp (decide (x ≠ c ∧ ¬ G x c))).and
        (every I fun y => unitOp (decide (G y x → ¬ G y c)))))

theorem andM_out (a b : Meter Bool) : (a.and b).out = true ↔ a.out = true ∧ b.out = true :=
  Iff.of_eq (Bool.and_eq_true _ _)

theorem girthM_out : (girthM G).out = decide (Girth G) := by
  apply Bool.eq_iff_iff.mpr
  simp only [girthM,andM_out,every,impliesM_out,decide_eq_true_eq,unitOp]
  constructor
  · rintro ⟨hl,h⟩
    refine ⟨hl,?_⟩
    intro x a u c h₁ h₂ h₃ h₄ h₅
    obtain ⟨⟨hne,he⟩,hy⟩ := h x a u c ⟨h₁,h₂,h₃,h₄,h₅⟩
    exact ⟨hne,he,fun {y} => hy y⟩
  · intro h
    refine ⟨h.loop,?_⟩
    rintro x a u c ⟨h₁,h₂,h₃,h₄,h₅⟩
    have hp := h.path h₁ h₂ h₃ h₄ h₅
    exact ⟨⟨hp.1,hp.2.1⟩,fun _ => hp.2.2⟩

def girthCost (n : ℕ) :=
  loop n 1 + loop n (loop n (loop n (loop n (1 + (1 + loop n 1 + 1) + 1)))) + 1

theorem girthM_steps : (girthM G).steps = girthCost (Fintype.card I) := by
  simp only [girthM,every,Meter.and,Meter.both,impliesM,unitOp,Finset.sum_const,
    Finset.card_univ,smul_eq_mul]
  rfl

def thirdM (r : Ring I) :=
  someOf I fun w => someOf I fun y =>
    unitOp (decide (G r.x w ∧ G w y ∧ G r.c y ∧
      r.a ≠ w ∧ r.b ≠ w ∧ r.u ≠ y ∧ r.z ≠ y ∧ y ≠ r.x ∧ r.c ≠ w))

def candidateM (r : Ring I) :=
  ((unitOp (decide (Cycle G r))).and (thirdM G r)).or
    (someOf I fun w => someOf I fun d => someOf I fun y =>
      unitOp (decide (Legal G (.two r w d y))))

def conflictM (r : Ring I) :=
  (candidateM G ⟨r.a,r.u,r.c,r.z,r.b,r.x⟩).or
  ((candidateM G ⟨r.u,r.c,r.z,r.b,r.x,r.a⟩).or
  ((candidateM G ⟨r.z,r.b,r.x,r.a,r.u,r.c⟩).or
  (candidateM G ⟨r.b,r.x,r.a,r.u,r.c,r.z⟩)))

def pinM (r : Ring I) :=
  ((unitOp (decide (Cycle G r))).and (thirdM G r)).both (conflictM G r)
    (fun b c => if b then some true else if c then some false else none)

theorem thirdM_out (r : Ring I) : (thirdM G r).out = decide (Third G r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [thirdM,someOf,unitOp,Third,decide_eq_true_eq]

theorem candidateM_out (r : Ring I) : (candidateM G r).out = decide (Candidate G r) := by
  apply Bool.eq_iff_iff.mpr
  simp only [candidateM,someOf,unitOp,Meter.and,Meter.or,Meter.both,thirdM_out,
    Candidate,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem pinM_out (r : Ring I) : (pinM G r).out = pin G r := by
  simp only [pinM,conflictM,unitOp,Meter.and,Meter.or,Meter.both,thirdM_out,candidateM_out,
    pin,Conflict,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]

def thirdCost (n : ℕ) := loop n (loop n 1)
def candidateCost (n : ℕ) := 1 + thirdCost n + 1 + loop n (thirdCost n) + 1

def pinCost (n : ℕ) :=
  let p := candidateCost n
  1 + thirdCost n + 1 + (p + (p + (p+p+1)+1)+1) + 1

theorem thirdM_steps (r : Ring I) : (thirdM G r).steps = thirdCost (Fintype.card I) := by
  simp only [thirdM,someOf,unitOp,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rfl

theorem pinM_steps (r : Ring I) : (pinM G r).steps = pinCost (Fintype.card I) := by
  simp only [pinM,conflictM,candidateM,someOf,unitOp,Meter.and,Meter.or,Meter.both,
    thirdM_steps,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rfl

assert_kernel_only girthM_out
assert_kernel_only girthM_steps
assert_kernel_only thirdM_out
assert_kernel_only thirdM_steps
assert_kernel_only pinM_out
assert_kernel_only pinM_steps

end TetraStereo.Combinatorics.HexagonCage.Runtime
