import TetraStereo.Combinatorics.UniversalMolMirrorSevenResult
import TetraStereo.Combinatorics.UniversalMolMirrorJointWords

/-!
# Two is the exact worst-case arity on seven sheets

Count common starting sheets. The upper bound holds for all alphabets
and all actions. The lower bound uses the two path assignments of the
connected linkage, including walks of unbounded length.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

theorem coincide (dual : Bool) (w : Word) :
    Joint.run (route dual) w = walk dual w := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [Joint.run,walk,ih]; rfl

theorem alone (ws : List Word) (n : ws.length ≤ 1) :
    Joint.trace (route false) ws = Joint.trace (route true) ws := by
  cases ws with
  | nil => simp [Joint.trace]
  | cons a t =>
    have z : t = [] := by simpa using n
    subst t
    obtain ⟨u,e⟩ := separate a
    unfold Joint.trace Joint.hits
    apply Finset.card_bijective u u.bijective
    intro i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,List.all_cons,List.all_nil,
      Bool.and_true,decide_eq_true_eq,coincide,← e _,Equiv.apply_eq_iff_eq]

theorem pair_reading :
    Joint.trace (route false) [first,second] = 1 ∧
    Joint.trace (route true) [first,second] = 0 := by
  decide +kernel

def Sufficient (k : ℕ) := ∀ (A : Type) (f g : A → Equiv.Perm Sheet),
  (∀ ws, List.length ws ≤ k → Joint.trace f ws = Joint.trace g ws) →
    ∃ u : Equiv.Perm Sheet, ∀ a i, u (f a i) = g a (u i)

theorem sharp (k : ℕ) : Sufficient k ↔ 2 ≤ k := by
  constructor
  · intro h
    by_contra small
    exact no_common (h Gate (route false) (route true) fun ws n => alone ws (by omega))
  intro lo A f g h
  exact Joint.words f g 2 (by decide +kernel) (fun ws n => h ws (n.trans lo))

assert_kernel_only alone
assert_kernel_only pair_reading
assert_kernel_only sharp
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

