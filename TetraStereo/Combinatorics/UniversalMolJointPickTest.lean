import TetraStereo.Combinatorics.UniversalMolJointGraphMeter
import TetraStereo.Combinatorics.UniversalMolJointSlope

/-!
# Two exact tests on the graph of a real affine function

Search both variables for a point of the graph where an expression
fails to vanish. For the second test specialize the first coordinate
to an integer and search the remaining scalar alone. Neither test
needs an algebraic number encoding for the selected point.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
open Universal

def exceptions (f : Formula (Fin 2)) (e : Plane) :=
  f.and (.not (.eq e 0))

def wholeLine (f : Formula (Fin 2)) (e : Plane) : Bool :=
  !decideSat [0,1] (exceptions f e)

def nonzeroAt (f : Formula (Fin 2)) (e : Plane) (n : ℕ) : Bool :=
  decideSat [()] (atIndex (exceptions f e) n)

variable {f : Formula (Fin 2)} {x y : ℝ}

theorem exceptions_iff (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) (e : Plane) (b t : ℝ) :
    (exceptions f e).Holds ![b,t] ↔ t = x+b*y ∧ e.eval ![b,t] ≠ 0 := by
  simp [exceptions,hf]

theorem wholeLine_iff (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) (e : Plane) :
    wholeLine f e = true ↔ ∀ b : ℝ, e.eval ![b,x+b*y] = 0 := by
  have full : ∀ i : Fin 2, i ∈ [0,1] := by decide
  rw [wholeLine,Bool.not_eq_true',reject_iff _ _ full]
  constructor
  · intro none b
    exact Classical.byContradiction fun bad => none _ ((exceptions_iff hf e b _).mpr ⟨rfl,bad⟩)
  intro vanish ρ bad
  have pair : ρ = ![ρ 0,ρ 1] := by funext i; fin_cases i <;> rfl
  rw [pair,exceptions_iff hf e] at bad
  exact bad.2 (by rw [bad.1,vanish])

theorem nonzeroAt_iff (hf : ∀ b t : ℝ, f.Holds ![b,t] ↔ t = x+b*y) (e : Plane) (n : ℕ) :
    nonzeroAt f e n = true ↔ e.eval ![(n:ℝ),x+(n:ℝ)*y] ≠ 0 := by
  rw [nonzeroAt,decideSat_iff _ _ (by simp)]
  constructor
  · rintro ⟨ρ,atPoint⟩
    have eq : ρ = fun _ => ρ () := by funext i; cases i; rfl
    rw [eq,atIndex_iff,exceptions_iff hf e] at atPoint
    simpa only [atPoint.1] using atPoint.2
  intro ne
  exact ⟨fun _ => x+(n:ℝ)*y,(atIndex_iff _ _ _).mpr
    ((exceptions_iff hf e _ _).mpr ⟨rfl,ne⟩)⟩

assert_kernel_only exceptions_iff
assert_kernel_only wholeLine_iff
assert_kernel_only nonzeroAt_iff

end TetraStereo.Combinatorics.UniversalStereo.Intrinsic.Joint.Line
