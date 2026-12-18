import TetraStereo.Combinatorics.UniversalMolClarSixAxis
import TetraStereo.Combinatorics.UniversalMolClarRanksTables

/-! # Singlets through order five

For even Y multiplicity, a nonzero word of weight at most five
uses at most two axes. These can always be rotated to X and Z.
Thus low X/Z data give all reduced matrices through order five of
the entrywise real part, for arbitrary complex singlet ensembles.
-/
namespace TetraStereo.Clar.Six
open Quantum Inertia Letter Quantum.Ranks
open scoped Classical
noncomputable section

variable {J : Type*} [Fintype J] [DecidableEq J] {r s t : ℕ}
  {A : Ens (Spin J) r} {B : Ens (Spin J) s}

def Restricted (t : ℕ) (A : Ens (Spin J) r) (B : Ens (Spin J) s) :=
  ∀ w, RealWord w → weight w ≤ t → read A (matrix w) = read B (matrix w)

theorem restricted_even (ha : Quantum.Invariant A) (hb : Quantum.Invariant B)
    (small : t ≤ 5) (m : Restricted t A B) (w : Quantum.Word J)
    (low : weight w ≤ t) (ev : Even (occurs Y w)) :
    read A (matrix w) = read B (matrix w) := by
  by_cases y : occurs Y w = 0
  · exact m w (omit_of_zero y) low
  by_cases x : occurs X w = 0
  · have real : RealWord (cycleAxis ∘ w) := by
      intro i
      have n := omit_of_zero x i
      cases e : w i <;> simp [e,cycleAxis] at n ⊢
    rw [cycle_read ha w,cycle_read hb w]
    exact m _ real (by rw [cycle_weight];exact low)
  by_cases z : occurs Z w = 0
  · have real : RealWord (cycleAxis ∘ cycleAxis ∘ w) := by
      intro i
      have n := omit_of_zero z i
      cases e : w i <;> simp [e,cycleAxis] at n ⊢
    rw [cycle_read ha w,cycle_read hb w,cycle_read ha (cycleAxis ∘ w),cycle_read hb (cycleAxis ∘ w)]
    exact m _ real (by rw [cycle_weight,cycle_weight];exact low)
  obtain ⟨k,hk⟩ := ev
  have p := partition_weight w
  have q := split_weight (a := X) (by decide) w
  have r := split_weight (a := Z) (by decide) w
  have f : other X w = 3 ∨ other Z w = 3 := by omega
  rcases f with u|u <;> rw [ha.cancel (by decide) (.inr u),hb.cancel (by decide) (.inr u)]

theorem part_read (A : Ens (Spin J) r) (w : Quantum.Word J) :
    read (realPart A) (matrix w) =
      if Even (occurs Y w) then read A (matrix w) else 0 := by
  rw [←moments,←moments,table_part,evenTable,show (yset w).card = occurs Y w from rfl]
  split <;> simp

theorem real_part_test (A : Ens (Spin J) r) {w : Quantum.Word J} (h : RealWord w) :
    read (realPart A) (matrix w) = read A (matrix w) := by
  have e : occurs Y w = 0 := by simp [occurs]; exact fun i => h i
  rw [part_read,e,if_pos Even.zero]

theorem low_part_iff (ha : Quantum.Invariant A) (hb : Quantum.Invariant B) (small : t ≤ 5) :
    UpTo t (realPart A) (realPart B) ↔ Restricted t A B := by
  constructor
  · intro h w real low
    rw [←real_part_test A real,←real_part_test B real]
    exact up_to_iff.mp h w low
  intro h
  apply up_to_iff.mpr
  intro w low
  rw [part_read,part_read]
  split
  next ev => exact restricted_even ha hb small h w low ev
  rfl

assert_kernel_only restricted_even
assert_kernel_only low_part_iff
end
end TetraStereo.Clar.Six
