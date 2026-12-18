import TetraStereo.Combinatorics.UniversalMolClarSixPartition
import TetraStereo.Combinatorics.UniversalMolClarTwoRight

/-! # Verifying components after deleting right vertices

Each uncut right vertex joins the two left endpoints of its
matching edges. A forest certificate gives a representative,
a distance and an edge leading to a smaller distance. The
local equations certify both constancy and maximality of the
component partition.
-/
namespace TetraStereo.Clar.Six
open Finset Packed
open scoped Classical
noncomputable section
variable {n : ℕ}

structure Forest where
  labels : ℕ
  levels : ℕ
  toward : ℕ

abbrev Slots (n : ℕ) := Fin (n+1)
abbrev Route (n : ℕ) := Slots n → Slots n
def leader (f : Forest) : Route n := field n 5 f.labels
def level (f : Forest) (i : Slots n) := (field n 5 f.levels i).val
def edge (f : Forest) : Route n := field n 5 f.toward

variable {H : Holes (n+1)} {P Q : Route n} {f : Forest}

def descends (H : Holes (n+1)) (P Q : Route n) (f : Forest) (i : Slots n) :=
  let j := edge f i
  !H j && ((P j == i && decide (level f (Q j) < level f i)) ||
            (Q j == i && decide (level f (P j) < level f i)))

def verifyTree (H : Holes (n+1)) (P Q : Route n) (f : Forest) :=
  (List.finRange (n+1)).all fun i =>
    leader f (leader f i) == leader f i &&
    (H i || leader f (P i) == leader f (Q i)) &&
    (leader f i == i || descends H P Q f i)

structure Groups (H : Holes (n+1)) (P Q : Route n) (f : Forest) : Prop where
  fixed : Stable (leader (n := n) f)
  joined : ∀ j, H j = false → leader f (P j) = leader f (Q j)
  step : ∀ i, leader f i ≠ i → ∃ j, H j = false ∧
    (P j = i ∧ level f (Q j) < level f i ∨ Q j = i ∧ level f (P j) < level f i)

theorem tree_ok (h : verifyTree H P Q f = true) : Groups H P Q f := by
  simp only [verifyTree,List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq] at h
  refine ⟨fun i => (h i).1.1,fun j p => (h j).1.2.resolve_left (by simp [p]),?_⟩
  intro i ne
  have k := (h i).2.resolve_left ne
  refine ⟨edge f i,?_⟩
  simpa [descends] using k

theorem Groups.constant (g : Groups H P Q f) {x : Slots n → Bool}
    (k : ∀ j, H j = false → x (P j) = x (Q j)) : Along (leader f) x := by
  suffices h : ∀ m i, level f i < m → x i = x (leader f i) from
    fun i => h _ i (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => intro i e;omega
  | succ m ih =>
    intro i e
    by_cases t : leader f i = i
    · rw [t]
    obtain ⟨j,p,⟨rfl,u⟩|⟨rfl,u⟩⟩ := g.step i t
    · rw [k _ p,g.joined _ p]
      exact ih _ (by omega)
    rw [←k _ p,←g.joined _ p]
    exact ih _ (by omega)

def cut (H : Holes (n+1)) (P : Route n) (z : Bits (Slots n)) :=
  ∀ j, H j = false → z (.inl (P j)) = z (.inr j)

def part (H : Holes (n+1)) (P : Route n) (f : Forest) : Sites (Slots n) → Sites (Slots n)
  | .inl i => .inl (leader f i)
  | .inr j => if H j then .inr j else .inl (leader f (P j))

theorem Groups.idem (g : Groups H P Q f) : Stable (part H P f) := by
  rintro (i|j)
  · exact congrArg Sum.inl (g.fixed i)
  cases e : H j <;> simp [part,e,g.fixed _]

theorem Groups.cut_iff (g : Groups H P Q f) (z : Bits (Slots n)) :
    cut H P z ∧ cut H Q z ↔ Along (part H P f) z := by
  constructor
  · rintro ⟨a,b⟩
    have h := g.constant (x := fun i => z (.inl i)) (fun j p => (a j p).trans (b j p).symm)
    rintro (i|j)
    · exact h _
    cases e : H j
    · simpa only [part,e,Bool.false_eq_true,if_false] using (a j e).symm.trans (h _)
    simp [part,e]
  intro ok
  have b (j) (e : H j = false) : z (.inl (leader f (P j))) = z (.inr j) := by
    simpa [part,e] using (ok (.inr j)).symm
  exact ⟨fun j e => (ok _).trans (b j e),fun j e => (ok _).trans
    (by rw [part,←g.joined _ e];exact b j e)⟩

theorem part_blocks (H : Holes (n+1)) (P : Route n) (f : Forest) :
    blocks (part H P f) = blocks (leader (n := n) f) + zeros H := by
  simp only [blocks,zeros,card_filter,Fintype.sum_sum_type]
  congr 1
  · exact sum_congr rfl fun i _ => by simp [part]
  exact sum_congr rfl fun j _ => by cases e : H j <;> simp [part,e]

assert_kernel_only Groups.cut_iff
assert_kernel_only part_blocks
end
end TetraStereo.Clar.Six
