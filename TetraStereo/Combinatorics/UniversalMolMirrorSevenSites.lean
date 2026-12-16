import TetraStereo.Combinatorics.UniversalMolMirrorSevenPose
import TetraStereo.Combinatorics.UniversalMolMirrorSevenLoops
import TetraStereo.Combinatorics.UniversalMolMirrorRegister

/-!
# The entire marked point set has a mirror plane

This match respects the three gate classes and the unmarked ends.
It would have to exchange the end roles. The graph prohibits that
exchange, even when every individual gate word admits it.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open HexagonStrip MolIdeal

def across : Equiv.Perm Vertex :=
  let f := fun x : Vertex => (exchange x.1,x.2)
  ⟨f,f,by intro x; simp [f],by intro x; simp [f]⟩

theorem mirror_pose (x : Vertex) : Michel.reflection (pose x) = pose (across x) := by
  rcases x with ⟨r,i⟩
  ext k
  cases r <;> fin_cases k <;> simp [pose,across,exchange,Michel.reflection]

theorem distinct : Function.Injective pose := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  have x := congrArg (fun a : V => a 0) h
  have y := congrArg (fun a : V => a 1) h
  have z := congrArg (fun a : V => a 2) h
  have last (a b c : ℝ) : (![a,b,c] : Fin 3 → ℝ) 2 = c := rfl
  cases r <;> cases s <;> norm_num [pose,last] at z
  all_goals norm_num [pose] at x y ⊢
  · exact Fin.ext x
  · exact Fin.ext x
  apply offset_unique _ _ i j
  exact_mod_cast y

def sameMark (i _j x _y : Vertex) := decide (mark i.1 = mark x.1)

theorem points : Symmetric sameMark pose := by
  refine ⟨across,?_,Michel.reflection,Michel.reflection_improper,mirror_pose⟩
  rintro ⟨r,i⟩ j
  apply decide_eq_true
  cases r <;> rfl

theorem across_not_graph :
    ¬∀ x y, adj false x y → adj false (across x) (across y) :=
  fun h => no_exchange across h (fun _ => rfl)

assert_kernel_only mirror_pose
assert_kernel_only distinct
assert_kernel_only points
assert_kernel_only across_not_graph
end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

