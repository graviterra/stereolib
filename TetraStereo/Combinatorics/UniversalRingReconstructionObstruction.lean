import TetraStereo.Combinatorics.UniversalRingBoundaryCycle
import TetraStereo.Combinatorics.UniversalRingBoundaryProbes

/-!
# Two regular four-site actions on the same ring skeleton

The bond colors distinguish forward from backward traversal in one
marking, and alternate around an undirected ring in the other. In both
cases the allowed permutations act sharply transitively. Their groups
are nonisomorphic, as witnessed by the square of the quarter turn.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Obstruction
open Universal.Choice.Orbit Equiv
noncomputable section

abbrev I := Fin 4

/-- True selects the cyclic group, false the four-group. -/
def step (b : Bool) (k i : I) : I :=
  if b then k + i else
    ![![0,1,2,3], ![1,0,3,2], ![2,3,0,1], ![3,2,1,0]] k i

def back (b : Bool) (k : I) : I := if b then -k else k

def mark (b : Bool) : Marking I where
  kind _ := 0
  bond i j := if step b i 1 = j then 1 else if step b i 3 = j then 2 else 0

theorem skeleton : ∀ b, Scan.Skeleton (mark b) := by
  unfold Scan.Skeleton
  decide

private theorem cancel : ∀ b k i, step b (back b k) (step b k i) = i ∧
    step b k (step b (back b k) i) = i := by decide

def shift (b : Bool) (k : I) : Perm I where
  toFun := step b k
  invFun := step b (back b k)
  left_inv i := (cancel b k i).1
  right_inv i := (cancel b k i).2

private theorem colors : ∀ b k i j, (mark b).bond (step b k i) (step b k j) =
    (mark b).bond i j := by decide

theorem allowed_shift (b : Bool) (k : I) : Allowed (mark b) (shift b k) :=
  ⟨fun _ => rfl, colors b k⟩

private theorem unique_color : ∀ b a j k, (mark b).bond a k = (mark b).bond 0 j →
    (a = k ↔ 0 = j) → k = step b a j := by decide

theorem normal {b : Bool} {g : Perm I} (h : Allowed (mark b) g) : g = shift b (g 0) := by
  apply Equiv.ext
  intro j
  exact unique_color b (g 0) j (g j) (h.2 0 j) g.injective.eq_iff

private theorem latin : ∀ b i j, ∃ k, step b k i = j := by decide

theorem transitive (b : Bool) (i j : I) : ∃ g, Allowed (mark b) g ∧ g i = j := by
  obtain ⟨k, h⟩ := latin b i j
  exact ⟨_, allowed_shift b k, h⟩

private theorem latin_unique : ∀ b i j k, step b j i = step b k i → j = k := by decide

theorem free {b : Bool} {g h : Perm I} (a : Allowed (mark b) g) (c : Allowed (mark b) h)
    (i : I) (e : g i = h i) : g = h := by
  rw [normal a, normal c] at e ⊢
  exact congrArg _ (latin_unique b i (g 0) (h 0) e)

theorem four (b : Bool) : (Probes.perms (mark b)).card = 4 := by
  have e : Probes.perms (mark b) = Finset.univ.image (shift b) := by
    ext g
    simp only [Probes.perms, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨fun h => ⟨g 0,(normal h).symm⟩, by rintro ⟨k,rfl⟩; exact allowed_shift b k⟩
  have inj : Function.Injective (shift b) := by
    intro i j h
    exact latin_unique b 0 i j (DFunLike.congr_fun h 0)
  rw [e, Finset.card_image_of_injective _ inj, Finset.card_univ]
  rfl

theorem klein_square {g : Perm I} (h : Allowed (mark false) g) : g * g = 1 := by
  rw [normal h]
  apply Equiv.ext
  intro i
  exact (cancel false (g 0) i).1

theorem quarter_square : shift true 1 * shift true 1 ≠ 1 := by
  intro h
  exact (by decide : (2 : I) ≠ 0) (DFunLike.congr_fun h 0)

theorem quarter_fourth : (shift true 1)^4 = 1 := by
  ext i
  fin_cases i <;> rfl

def group (b : Bool) : Subgroup (Perm I) where
  carrier := {g | Allowed (mark b) g}
  one_mem' := Allowed.refl _
  mul_mem' := fun {_ _} a c => Allowed.trans c a
  inv_mem' := fun {_} => Allowed.symm

theorem no_iso : IsEmpty (group true ≃* group false) := by
  constructor
  intro e
  let q : group true := ⟨shift true 1, allowed_shift _ _⟩
  have sq : e q * e q = 1 := Subtype.ext (klein_square (e q).property)
  rw [← map_mul, ← map_one e] at sq
  exact quarter_square (congrArg Subtype.val (e.injective sq))

assert_kernel_only skeleton
assert_kernel_only allowed_shift
assert_kernel_only normal
assert_kernel_only transitive
assert_kernel_only free
assert_kernel_only four
assert_kernel_only klein_square
assert_kernel_only quarter_square
assert_kernel_only quarter_fourth
assert_kernel_only no_iso

end
end TetraStereo.Combinatorics.RingBoundary.Obstruction
