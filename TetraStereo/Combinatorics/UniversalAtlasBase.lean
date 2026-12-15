import TetraStereo.Combinatorics.UniversalStereo

/-!
# Local restrictions of one complete squared-distance table

Each tested subset may use its own Cartesian witness. Only the entries
of the distance table and the requested stereochemical conditions are
shared. Hands carry their absolute signs in the supplied label order.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Atlas
open HexagonStrip

variable {I : Type}

def support : Constraint I → List I
  | .bond i j _ | .nonbond i j _ => [i,j]
  | .dot i x j _ | .bend i x j _ => [i,x,j]
  | .hand x i j k _ => [x,i,j,k]
  | .alkene l a b r _ => [l,a,b,r]
  | .disjoint a b c d => [a,b,c,d]

def IsMetric : Constraint I → Prop
  | .hand _ _ _ _ _ => False
  | _ => True

def TableOn (D : I → I → ℝ) (p : I → V) (xs : List I) :=
  ∀ i ∈ xs, ∀ j ∈ xs, ‖p i-p j‖^2 = D i j

def On (D : I → I → ℝ) (cs : List (Constraint I)) (xs : List I) :=
  ∃ p : I → V, TableOn D p xs ∧ Set.InjOn p {i | i ∈ xs} ∧
    ∀ c ∈ cs, support c ⊆ xs → c.Holds p

def AtMost (D : I → I → ℝ) (cs : List (Constraint I)) (n : ℕ) :=
  ∀ xs : List I, xs.length ≤ n → On D cs xs

def Global (D : I → I → ℝ) (cs : List (Constraint I)) :=
  ∃ p, (∀ i j, ‖p i-p j‖^2 = D i j) ∧ Realizes cs p

theorem Global.on {D : I → I → ℝ} {cs : List (Constraint I)} (g : Global D cs)
    (xs : List I) : On D cs xs := by
  obtain ⟨p,d,inj,ok⟩ := g
  exact ⟨p,fun i _ j _ => d i j,inj.injOn,fun c hc _ => ok c hc⟩

assert_kernel_only Global.on

end TetraStereo.Combinatorics.UniversalStereo.Atlas
