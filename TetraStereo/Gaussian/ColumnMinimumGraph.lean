import TetraStereo.Gaussian.ScalarMatrixRules

/-!
# Graviterra — old graphs under two-piece formulas

These are literal finite relational operations. The scalar field ℚ is
used only for the displayed scalar maps and the sum graph.
-/

noncomputable section
namespace Graviterra.ColumnMinimum.Graph
open ScalarTerms Set Function
variable {V : Type} [AddCommGroup V] {D : Old V} {F G : V → V}

theorem compose (hf : D.has (ScalarTerms.graph F)) (hg : D.has (ScalarTerms.graph G)) :
    D.has (ScalarTerms.graph (fun x => F (G x))) := by
  let i : Bool → Option Bool := ScalarLift.pair (some false) none
  let j : Bool → Option Bool := ScalarLift.pair none (some true)
  have h := D.drop (D.cap (D.pull i hg) (D.pull j hf))
  convert h using 1
  ext v
  change F (G (v false)) = v true ↔ ∃ w, G (v false) = w ∧ F w = v true
  simp

theorem inverse (hf : D.has (ScalarTerms.graph F)) (h : Bijective F) :
    D.has (ScalarTerms.graph (Equiv.ofBijective F h).symm) := by
  convert D.pull Bool.not hf using 1
  ext v
  change (Equiv.ofBijective F h).symm (v false) = v true ↔ F (v true) = v false
  exact (Equiv.symm_apply_eq _).trans eq_comm

variable [Module ℚ V] (lin : WithLinear D ℚ)
include lin

theorem twice (hf : D.has (ScalarTerms.graph F)) :
    D.has (ScalarTerms.graph (fun x => F x + F x)) := by
  simpa only [two_smul] using compose (lin.scalar (2:ℚ)) hf

theorem negate (hf : D.has (ScalarTerms.graph F)) :
    D.has (ScalarTerms.graph (fun x => -F x)) := by
  simpa only [neg_one_smul] using compose (lin.scalar (-1:ℚ)) hf

theorem shift (hf : D.has (ScalarTerms.graph F)) :
    D.has (ScalarTerms.graph (fun x => F x - x)) := by
  let i : Bool → Option Bool := ScalarLift.pair (some false) none
  have h := D.drop (D.cap (D.pull i hf) lin.sum)
  convert h using 1
  ext v
  change F (v false) - v false = v true ↔
    ∃ w, F (v false) = w ∧ v false + v true = w
  rw [sub_eq_iff_eq_add,add_comm (v true),eq_comm]
  simp

theorem patch {N L : Set (Unit → V)} (hn : D.has N) (hl : D.has L)
    (split : ∀ w, ∃ x ∈ N, ∃ y ∈ L, x+y = w)
    (hf : D.has (ScalarTerms.graph F)) (hg : D.has (ScalarTerms.graph G))
    (U : V → V) (e : ∀ x ∈ N, ∀ y ∈ L, U (x () + y ()) = F (x ()) + G (y ())) :
    D.has (ScalarTerms.graph U) := by
  let i : Unit → Bool := fun _ => false
  have h := ScalarMatrixRules.sum lin (D.cap hf (D.pull i hn)) (D.cap hg (D.pull i hl))
  convert h using 1
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,y,hy,hxy⟩ := split (fun _ => v false)
    have he : x () + y () = v false := congrFun hxy ()
    refine ⟨ScalarLift.pair (x ()) (F (x ())),⟨rfl,hx⟩,
      ScalarLift.pair (y ()) (G (y ())),⟨rfl,hy⟩,?_⟩
    funext j
    cases j
    · exact he
    exact (e x hx y hy).symm.trans ((congrArg U he).trans hv)
  rintro ⟨a,ha,b,hb,rfl⟩
  change U (a false + b false) = a true + b true
  exact (e _ ha.2 _ hb.2).trans (congrArg₂ (· + ·) ha.1 hb.1)

end Graviterra.ColumnMinimum.Graph

#print axioms Graviterra.ColumnMinimum.Graph.compose
#print axioms Graviterra.ColumnMinimum.Graph.inverse
#print axioms Graviterra.ColumnMinimum.Graph.shift
#print axioms Graviterra.ColumnMinimum.Graph.patch
