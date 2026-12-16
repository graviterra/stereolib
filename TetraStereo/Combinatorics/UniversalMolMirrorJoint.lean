import TetraStereo.Combinatorics.UniversalMolMirrorReturns

/-!
# One shared start distinguishes two return laws

Read from the left, with A the spin and B the involution. B returns
three sheets and A A B A⁻¹ returns one in each network. The singleton
belongs to the triple only on the point side.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

abbrev Word := List (Gate × Bool)
def first : Word := [(.flip,false)]
def second : Word := [(.spin,false),(.spin,false),(.flip,false),(.spin,true)]

def common (d : Bool) (u v : Word) (i : Sheet) :=
  walk d u i = i ∧ walk d v i = i

theorem table : ∀ i : Sheet,
    (walk false first i = i ↔ i = 3 ∨ i = 4 ∨ i = 6) ∧
    (walk true first i = i ↔ i = 0 ∨ i = 2 ∨ i = 3) ∧
    (walk false second i = i ↔ i = 6) ∧
    (walk true second i = i ↔ i = 4) := by
  decide +kernel

theorem joint : (∀ i, common false first second i ↔ i = 6) ∧
    (∀ i, ¬common true first second i) := by
  unfold common
  decide +kernel

def Aligns (u : Equiv.Perm Sheet) (w : Word) :=
  ∀ i, u (walk false w i) = walk true w (u i)

theorem incompatible (u : Equiv.Perm Sheet) : ¬(Aligns u first ∧ Aligns u second) := by
  rintro ⟨l,r⟩
  obtain ⟨a,b⟩ := (joint.1 6).mpr rfl
  exact joint.2 (u 6) ⟨by rw [← l,a],by rw [← r,b]⟩

theorem aligns_walk {u : Equiv.Perm Sheet}
    (h : ∀ g i, u (route false g i) = route true g (u i)) (w : Word) : Aligns u w := by
  have k (a : Gate × Bool) (i) : u (step false a i) = step true a (u i) := by
    rcases a with ⟨g,_|_⟩
    · exact h g i
    change u ((route false g).symm i) = (route true g).symm (u i)
    apply (route true g).injective
    rw [← h,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  induction w with
  | nil => exact fun _ => rfl
  | cons a w ih =>
    intro i
    simp only [walk,Equiv.trans_apply,ih _,k]

theorem no_common :
    ¬∃ u : Equiv.Perm Sheet, ∀ g i, u (route false g i) = route true g (u i) := by
  rintro ⟨u,h⟩
  exact incompatible u ⟨aligns_walk h _,aligns_walk h _⟩

assert_kernel_only table
assert_kernel_only joint
assert_kernel_only incompatible
assert_kernel_only no_common
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

