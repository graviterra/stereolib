import TetraStereo.Combinatorics.UniversalChoiceDualSearchRows
import TetraStereo.Combinatorics.UniversalEnergyScaleSyntax

/-!
# Eliminating all scalar test coordinates

The measured weights are the free variables. The scalar test uses
one real coordinate per atom. With no measured labels there is no
free variable to use as a filler, so the resulting closed condition
is decided directly.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Dual

variable {I M α : Type}
open Energy.Scale

variable [DecidableEq I] [DecidableEq M] {atoms : List I} {ms : List M}

def forAtoms (atoms : List I) (ms : List M) (f : Formula (I ⊕ M)) : Formula M :=
  match ms with
  | [] => if decideSat (atoms.map Sum.inl) f.not then .bot else .top
  | m::_ => everyF atoms m f

theorem forAtoms_iff (hi : ∀ i, i ∈ atoms) (hm : ∀ m, m ∈ ms)
    (f : Formula (I ⊕ M)) (w : M → ℝ) :
    (forAtoms atoms ms f).Holds w ↔ ∀ x : I → ℝ, f.Holds (Sum.elim x w) := by
  cases ms with
  | cons m ms => exact everyF_iff _ hi m f w
  | nil =>
    have full : ∀ j : I ⊕ M, j ∈ atoms.map Sum.inl := by
      rintro (i|m)
      · exact List.mem_map.mpr ⟨i,hi i,rfl⟩
      exact (List.not_mem_nil (hm m)).elim
    have closed : (forAtoms atoms ([] : List M) f).Holds w ↔
        decideSat (atoms.map Sum.inl) f.not = false := by
      rw [forAtoms]
      cases decideSat (atoms.map Sum.inl) f.not <;> simp
    rw [closed,reject_iff _ _ full]
    simp only [Formula.Holds,not_not]
    constructor
    · exact fun h x => h _
    intro h y
    have e : y = Sum.elim (y ∘ Sum.inl) w := by
      funext j
      cases j with
      | inl => rfl
      | inr m => exact (List.not_mem_nil (hm m)).elim
    rw [e]
    exact h _

def scalarSquare (edge : I × I) : Expr (I ⊕ M) :=
  let d : Expr (I ⊕ M) := .var (.inl edge.1) - .var (.inl edge.2)
  d*d

def test (atoms : List I) (ms : List M) (edges : M → I × I) (target : I × I)
    (s : ℚ) : Formula M :=
  forAtoms atoms ms (.le (.rat s * scalarSquare target)
    (addRows (fun m => .var (.inr m) * scalarSquare (edges m)) ms.dedup))

theorem test_iff [Fintype M] (hi : ∀ i, i ∈ atoms) (hm : ∀ m, m ∈ ms)
    (edges : M → I × I) (target : I × I) (s : ℚ) (w : M → ℝ) :
    (test atoms ms edges target s).Holds w ↔
      ∀ x : I → ℝ, (s:ℝ) * (x target.1 - x target.2)^2 ≤
        ∑ m, w m * (x (edges m).1 - x (edges m).2)^2 := by
  rw [test,forAtoms_iff hi hm]
  simp only [Formula.Holds,scalarSquare,addRows_eval,sum_distinct hm,Expr.eval,
    Sum.elim_inl,Sum.elim_inr,pow_two]

assert_kernel_only forAtoms_iff
assert_kernel_only test_iff

end TetraStereo.Combinatorics.Universal.Choice.Dual
