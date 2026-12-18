import TetraStereo.Combinatorics.UniversalMolClarSixCurvePhysical

/-! # Confinement turns the two lines into a fixed supplementary menu
-/
namespace TetraStereo.Clar.Six.Curve
open Finset LinearMap
open scoped ComplexConjugate
open scoped Classical
noncomputable section

open Quantum Inertia Matching Support
variable {I : Type*} [Fintype I] {E : I → I → Prop} {R : Sites I → Dial} {n : ℕ}

def spanMap (E : I → I → Prop) : Coeff E →ₗ[ℂ] Vector (Sites I) where
  toFun := synthesize
  map_add' x y := by
    funext s
    simp [synthesize,add_mul,sum_add_distrib]
  map_smul' c x := by
    funext s
    simp [synthesize,mul_sum,mul_assoc]

variable [DecidableEq I]

theorem matching_curve (c : Chart E) (q : Fintype.card (Drawing E) = n) (d : 2 ≤ n) :
    ∃ R : Sites I → Dial, cost univ.toList R < n ∧ Recovers R (spanMap E) n :=
  phase_retrieval (F := spanMap E) (synthesize_inj c) ((Module.finrank_pi ℂ).trans q) d

variable {f g : Bits I → ℂ}

theorem equal_drawn (h : Recovers R (spanMap E) n)
    (a : Drawn E (vector f)) (b : Drawn E (vector g))
    (u : ∀ j : Fin (2*n-1), probability R (base j) f = probability R (base j) g)
    (v : ∀ j : Fin (2*n-3), probability R (extra j) f = probability R (extra j) g) :
    gram (vector f) = gram (vector g) := by
  obtain ⟨x,rfl⟩ := drawn_vector.mp a
  obtain ⟨y,rfl⟩ := drawn_vector.mp b
  obtain ⟨t,e,k⟩ := h x y u v
  change gram (vector (spanMap E x)) = gram (vector (spanMap E y))
  rw [k,map_smul,phase_gram _ e]

def list (R : Sites I → Dial) (n : ℕ) (j : Fin (2*n-3)) : Menu.Reading (Bits I) :=
  Six.probe (Product.effect (initial R (extra j)))

def Uniform (E : I → I → Prop) (R : Sites I → Dial) (n : ℕ) : Prop :=
  ∀ f g : Bits I → ℂ, Drawn E (vector f) → Six.Products (vector f) (vector g) →
    (∀ j, list R n j (gram (vector f)) = list R n j (gram (vector g))) →
      gram (vector f) = gram (vector g)

theorem uniform (c : Chart E) (h : Recovers R (spanMap E) n) : Uniform E R n := by
  intro u v a b t
  have m := a.confine_x c (have_z b) (have_x b)
  refine equal_drawn h a m (fun j => have_base b j) ?_
  intro j
  simpa only [list,probe_product] using t j

theorem Uniform.separates (h : Uniform E R n) : Menu.separates E (list R n) :=
  fun f g a _ _ _ _ u => h f g a u

theorem upper (c : Chart E) (q : Fintype.card (Drawing E) = n) (d : 2 ≤ n) :
    ∃ R : Sites I → Dial, cost univ.toList R < n ∧ Uniform E R n := by
  obtain ⟨R,w,h⟩ := matching_curve c q d
  exact ⟨R,w,uniform c h⟩

assert_kernel_only matching_curve
assert_kernel_only equal_drawn
assert_kernel_only upper
end
end TetraStereo.Clar.Six.Curve
