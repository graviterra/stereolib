import TetraStereo.Combinatorics.UniversalMolMirrorDuality
import TetraStereo.Combinatorics.UniversalMolMirrorCycleType
import TetraStereo.Combinatorics.UniversalMolMirrorJoint

/-!
# A single connected network fools every separate gate-return comparison

Each letter is a loop using one gate and the plain return path. Its
opposite exchanges the two ends, retaining the gate and traversal order
of the letters. Individual return permutations are conjugate, even for
arbitrarily long words. Two words on a shared sheet rule out a common
conjugacy. This measurement does not include individual bond lengths.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

theorem separate (w : Word) : ∃ u : Equiv.Perm Sheet, Aligns u w :=
  conjugate _ _ (every_power w)

def opposite (w : Word) : Word := w.map fun a => (a.1,!a.2)

def renumber : Equiv.Perm Sheet := ⟨reflect,reflect,reflect_reflect,reflect_reflect⟩

theorem step_opposite (a : Gate × Bool) (i : Sheet) :
    reflect (step true a i) = step false (a.1,!a.2) (reflect i) := by
  rcases a with ⟨g,_|_⟩
  · change reflect (route true g i) = (route false g).symm (reflect i)
    exact (route false g).eq_symm_apply.mpr (reverse_path true g i)
  change reflect ((route true g).symm i) = route false g (reflect i)
  have h := reverse_path true g ((route true g).symm i)
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

theorem walk_opposite (w : Word) (i : Sheet) :
    reflect (walk true w i) = walk false (opposite w) (reflect i) := by
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    change reflect (walk true w (step true a i)) =
      walk false (opposite w) (step false (a.1,!a.2) (reflect i))
    rw [ih,step_opposite]

def CompatibleStart (u : Equiv.Perm Sheet) (w : Word) :=
  ∀ i, u (walk false w i) = walk false (opposite w) (u i)

theorem individual (w : Word) : ∃ u : Equiv.Perm Sheet, CompatibleStart u w := by
  obtain ⟨u,h⟩ := separate w
  refine ⟨u.trans renumber,fun i => ?_⟩
  change reflect (u (walk false w i)) = walk false (opposite w) (reflect (u i))
  rw [h,walk_opposite]

theorem shared :
    (∀ i, common false first second i ↔ i = 6) ∧
    (∀ i, ¬common false (opposite first) (opposite second) i) := by
  refine ⟨joint.1,?_⟩
  unfold common
  decide +kernel

theorem two : ¬∃ u, CompatibleStart u first ∧ CompatibleStart u second := by
  rintro ⟨u,l,r⟩
  obtain ⟨a,b⟩ := (joint.1 6).mpr rfl
  exact shared.2 (u 6) ⟨by rw [← l,a],by rw [← r,b]⟩

theorem no_exchange (σ : Equiv.Perm Vertex)
    (edges : ∀ x y, adj false x y → adj false (σ x) (σ y)) :
    ¬∀ x, (σ x).1 = exchange x.1 := by
  intro roles
  apply no_common
  apply induces (σ.trans D)
  · intro x
    rw [Equiv.trans_apply,D_roles,roles,exchange_exchange]
  exact fun x y e => (D_adj ..).mp (edges x y e)

/-- Use actual edges. The second endpoint of a two-edge crossing of
one gate is unique for a given starting sheet on either side. -/
def crosses (a : Gate × Bool) (i j : Sheet) :=
  ∃ k : Sheet,
    adj false ((if a.2 then Role.right else Role.left),i) (Role.via a.1,k) ∧
    adj false (Role.via a.1,k) ((if a.2 then Role.left else Role.right),j)

theorem crosses_iff (a : Gate × Bool) (i j : Sheet) :
    crosses a i j ↔ j = step false a i := by
  rcases a with ⟨g,_|_⟩
  · simp [crosses,adj,step]
  simp [crosses,adj,step,Equiv.eq_symm_apply,eq_comm]

/-- At a fixed base end a positive letter goes out on the named gate
and back on plain. Its inverse goes out on plain and back on the gate.
Both legs of every letter meet at the same intermediate vertex. -/
def excursion (right : Bool) (a : Gate × Bool) (i j : Sheet) : Prop :=
  if a.2 then ∃ k, crosses (.plain,right) i k ∧ crosses (a.1,!right) k j
  else ∃ k, crosses (a.1,right) i k ∧ crosses (.plain,!right) k j

def loopSteps (right : Bool) : Word → Sheet → Sheet → Prop
  | [],i,j => j = i
  | a::w,i,j => ∃ k, excursion right a i k ∧ loopSteps right w k j

theorem loopSteps_iff (w : Word) (i j : Sheet) :
    loopSteps false w i j ↔ j = walk false w i := by
  have leg (a : Gate × Bool) (u v : Sheet) : excursion false a u v ↔ v = step false a u := by
    rcases a with ⟨g,b⟩
    cases b <;> simp [excursion,crosses_iff,step,route]
  induction w generalizing i with
  | nil => rfl
  | cons a w ih => simp [loopSteps,leg,ih,walk]

theorem opposite_steps (w : Word) (i j : Sheet) :
    loopSteps true w i j ↔ j = walk false (opposite w) i := by
  have leg (a : Gate × Bool) (u v : Sheet) :
      excursion true a u v ↔ v = step false (a.1,!a.2) u := by
    rcases a with ⟨g,b⟩
    cases b <;> simp [excursion,crosses_iff,step,route]
  induction w generalizing i with
  | nil => rfl
  | cons a w ih =>
    simp only [loopSteps,leg,ih,opposite,List.map_cons,walk,Equiv.trans_apply,exists_eq_left]

assert_kernel_only opposite_steps
assert_kernel_only separate
assert_kernel_only individual
assert_kernel_only shared
assert_kernel_only two
assert_kernel_only no_exchange
assert_kernel_only loopSteps_iff
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

