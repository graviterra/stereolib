import TetraStereo.Combinatorics.SingleLeafForkActivation

namespace TetraStereo.Combinatorics.ForkClassReadout

open SingleLeafForkActivation (Tree)

/-- Reflection reverses the local orientation at every fork. -/
def mirror : Tree → Tree
  | .leaf b => .leaf (!b)
  | .fork a b => .fork (mirror b) (mirror a)

@[simp] theorem mirror_twice (t : Tree) : mirror (mirror t) = t := by
  induction t with
  | leaf b => cases b <;> rfl
  | fork a b ha hb => simp [mirror, ha, hb]

theorem fork_self_mirror_iff (a b : Tree) :
    mirror (.fork a b) = .fork a b ↔ b = mirror a := by
  constructor
  · intro h
    exact (Tree.fork.inj h).2.symm
  · rintro rfl
    simp [mirror]

/-- Ordinals of the three structural daughter relations. Applying these as
CIP unit kinds requires independent evidence at the occurrence. -/
def kind (a b : Tree) : Nat :=
  if b = a then 0 else if b = mirror a then 1 else 2

/-- Abstract two-stage comparison. The left side wins a strict greater-than
comparison; a marker awards a tie in the first stage to the right. -/
inductive Reading where
  | zTwo | eTwo | eThree
  deriving DecidableEq

def read (a test reference : Tree) : Reading :=
  if kind a test > kind a reference then .zTwo
  else if kind a test < kind a reference then .eTwo else .eThree

theorem exact_read (a b : Tree) :
    read a b a = (if b = a then .eThree else .zTwo) := by
  by_cases h : b = a <;> by_cases k : b = mirror a <;> by_cases m : mirror a = a <;>
    simp_all [read, kind]

theorem orbit_read (a b : Tree) :
    read a b (mirror a) =
      (if b = mirror a then .eThree else if b = a then .eTwo else .zTwo) := by
  by_cases h : b = a <;> by_cases k : b = mirror a <;> by_cases m : mirror a = a <;>
    simp_all [read, kind]

theorem mirror_test (a : Tree) :
    read a (mirror a) a = .eThree ↔ mirror a = a := by
  rw [exact_read]
  split <;> simp_all

/-- Varying an equality reference separates every pair of ordered inputs. -/
theorem same_in_all_exact_contexts_iff (x y : Tree) :
    (∀ reference, read reference x reference = read reference y reference) ↔ x = y := by
  constructor
  · intro h
    have hx := h x
    rw [exact_read, exact_read] at hx
    by_cases hxy : y = x
    · exact hxy.symm
    · simp [hxy] at hx
  · rintro rfl
    intro _
    rfl

end TetraStereo.Combinatorics.ForkClassReadout
