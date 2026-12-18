import TetraStereo.Combinatorics.UniversalMolClarSixSelectFinite

/-! # Products with one prescribed operator
-/
namespace TetraStereo.Clar.Six.Selection
open Finset Quantum MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def held (j : Sites I) (M : Obs Bool) (t : Sites I × Bool → ℕ) :=
  tens (Function.update (cell ∘ ratios false t) j M)

def fixedPoly (j : Sites I) (M : Obs Bool) (i : Sites I) (x y : Bool) : Poly (Sites I × Bool) :=
  if i = j then C (M x y) else pencil false i x y

theorem sample_held (D : Obs (Bits I)) (j : Sites I) (M : Obs Bool) (t : Sites I × Bool → ℕ) :
    eval (place t) (poly D (fixedPoly j M)) = pair D (held j M t) := by
  refine evaluate D t (fixedPoly j M) (Function.update (cell ∘ ratios false t) j M) ?_
  intro i x y
  by_cases h : i = j
  · rw [fixedPoly,if_pos h,h,Function.update_self,eval_C]
  rw [fixedPoly,if_neg h,Function.update_of_ne h,pencil_eval]
  rfl

def Fixed (j : Sites I) (M : Obs Bool) (i : Sites I) (A : Obs Bool) :=
  if i = j then A = M else Local false A

theorem held_vanish {j : Sites I} {M : Obs Bool} {D : Obs (Bits I)}
    (h : ∀ t, pair D (held j M t) = 0) {L : Sites I → Obs Bool}
    (k : L j = M) (g : ∀ i, i ≠ j → Quantum.Sym (L i)) :
    pair D (tens L) = 0 := by
  have e (i : Sites I) : Span (Fixed j M i) (L i) := by
    by_cases p : i = j
    · exact .atom (by simpa [Fixed,p] using k)
    exact (symmetric false (g i p)).mono (by intro v u; simpa [Fixed,p] using u)
  have m (A : Obs (Bits I)) : pair (0 : Obs (Bits I)) A = 0 := by simp [pair]
  rw [←m (tens L)]
  apply Span.equal (tens_span L e)
  rintro _ ⟨V,u,rfl⟩
  have ex (i : Sites I) : ∃ a b, i ≠ j → V i = cell (ratio false a b) := by
    by_cases p : i = j
    · exact ⟨0,0,fun n => (n p).elim⟩
    obtain ⟨a,b,r⟩ := show Local false (V i) by simpa [Fixed,p] using u i
    exact ⟨a,b,fun _ => r⟩
  choose s t eq using ex
  let x := fun i : Sites I × Bool => if i.2 then t i.1 else s i.1
  have v : V = Function.update (cell ∘ ratios false x) j M := by
    funext i
    by_cases p : i = j
    · rw [p,Function.update_self]; simpa [Fixed] using u j
    rw [Function.update_of_ne p]
    exact eq _ p
  rw [m,v]
  exact h x

theorem both {D E : Obs (Bits I)} {j : Sites I} {F G : Obs Bool}
    (d : ¬ ∀ t, pair D (held j F t) = 0)
    (e : ¬ ∀ t, pair E (held j G t) = 0) :
    ∃ t, pair D (held j F t) ≠ 0 ∧ pair E (held j G t) ≠ 0 := by
  have ne {A : Obs (Bits I)} {M : Obs Bool} (n : ¬ ∀ t, pair A (held j M t) = 0) :
      poly A (fixedPoly j M) ≠ 0 := by
    intro u
    apply n
    intro t
    rw [←sample_held,u,map_zero]
  obtain ⟨t,h⟩ := avoid _ (mul_ne_zero (ne d) (ne e))
  rw [map_mul,sample_held,sample_held] at h
  exact ⟨t,left_ne_zero_of_mul h,right_ne_zero_of_mul h⟩

assert_kernel_only held_vanish
assert_kernel_only both
end
end TetraStereo.Clar.Six.Selection
