import TetraStereo.Combinatorics.UniversalMolJointPickTest
import TetraStereo.Combinatorics.UniversalMolJointJets

/-!
# Executable choice of a regular point on the line

Select a polynomial vanishing on the entire line together with a
nonnegative integer at which the vertical derivative is nonzero.
On an actual affine graph the finite list always contains such a pair.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal

def good (f : Formula (Fin 2)) (p : Probe) : Bool :=
  wholeLine f p.1 && nonzeroAt f (diffAt 1 p.1) p.2

theorem good_iff {f : Formula (Fin 2)} {x y : ℝ}
    (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) (p : Probe) :
    good f p = true ↔ (∀ b : ℝ, p.1.eval ![b,x+b*y] = 0) ∧
      (diffAt 1 p.1).eval ![(p.2:ℝ),x+(p.2:ℝ)*y] ≠ 0 := by
  rw [good,Bool.and_eq_true,wholeLine_iff hf,nonzeroAt_iff hf]

def pick (f : Formula (Fin 2)) : Probe :=
  ((probes f).find? (good f)).getD (0,0)

theorem pick_found {f : Formula (Fin 2)} {x y : ℝ}
    (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) :
    (probes f).find? (good f) = some (pick f) := by
  unfold pick
  cases e : (probes f).find? (good f) with
  | none =>
    obtain ⟨p,m,h⟩ := exists_probe hf
    exact False.elim (List.find?_eq_none.mp e p m ((good_iff hf p).mpr h))
  | some _ => rfl

theorem pick_spec {f : Formula (Fin 2)} {x y : ℝ}
    (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) : good f (pick f) = true :=
  List.find?_some (pick_found hf)

theorem pick_mem {f : Formula (Fin 2)} {x y : ℝ}
    (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) : pick f ∈ probes f :=
  List.mem_of_find?_eq_some (pick_found hf)

assert_kernel_only good_iff
assert_kernel_only pick_found
assert_kernel_only pick_spec
assert_kernel_only pick_mem

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
