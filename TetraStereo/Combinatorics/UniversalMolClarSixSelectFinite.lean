import TetraStereo.Combinatorics.UniversalMolClarSixSelectSpan

/-! # One outcome separates a finite family
-/
namespace TetraStereo.Clar.Six.Selection
open Finset Quantum MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section

variable {I J : Type*} [Fintype I] [DecidableEq I]

def poly (D : Obs (Bits I)) (r : Sites I → Bool → Bool → Poly J) :=
  ∑ x, ∑ y, C (D x y) * ∏ i, r i (x i) (y i)

theorem evaluate (D : Obs (Bits I)) (t : J → ℕ) (r : Sites I → Bool → Bool → Poly J)
    (M : Sites I → Obs Bool) (h : ∀ i s u, eval (place t) (r i s u) = M i s u) :
    eval (place t) (poly D r) = pair D (tens M) := by
  simp only [poly,pair,tens,map_sum,map_mul,map_prod,eval_C,h]

def coordinate (b : Bool) (i : Sites I) : Poly (Sites I × Bool) :=
  X (i,false) + if b then C Complex.I * X (i,true) else 0

def pencil (b : Bool) (i : Sites I) (x y : Bool) : Poly (Sites I × Bool) :=
  (if x then bar (coordinate b i) else 1) * (if y then coordinate b i else 1)

omit [Fintype I] [DecidableEq I] in
theorem pencil_eval (b : Bool) (t : Sites I × Bool → ℕ) (i : Sites I) (x y : Bool) :
    eval (place t) (pencil b i x y) = cell (ratios b t i) x y := by
  have c : eval (place t) (coordinate b i) = ratios b t i := by
    cases b <;> simp [coordinate,place,ratios,ratio]
  have h (k) : conj (place t k) = place t k := by simp [place]
  cases x <;> cases y <;>
    simp [pencil,cell,Physical.projector,localRow,evalBar h,c]

theorem sample (D : Obs (Bits I)) (b : Bool) (t : Sites I × Bool → ℕ) :
    eval (place t) (poly D (pencil b)) = pair D (tens (cell ∘ ratios b t)) :=
  evaluate D t (pencil b) _ (pencil_eval b t)

theorem finite (b : Bool) (S : Finset (Obs (Bits I))) :
    ∃ t : Sites I × Bool → ℕ, ∀ D ∈ S, ∀ E ∈ S,
      pair D (Product.effect (setting (ratios b t) (first I))) =
        pair E (Product.effect (setting (ratios b t) (first I))) → Together b D E := by
  obtain ⟨t,h⟩ := separate (fun D => poly D (pencil b)) S
  refine ⟨t,fun D d E e u s => ?_⟩
  rw [lab_iff,first_eq,←sample,←sample] at u
  rw [←sample,←sample,h D d E e u]

omit [Fintype I] [DecidableEq I] in
theorem real_ratios (t : Sites I × Bool → ℕ) (z : Bits I) :
    Product.IsReal (setting (ratios false t) z) :=
  real_setting (by intro i; simp [ratios,ratio]) z

assert_kernel_only finite
assert_kernel_only real_ratios
end
end TetraStereo.Clar.Six.Selection
