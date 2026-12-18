import TetraStereo.Combinatorics.UniversalMolClarStripIsolation

/-! # Rank-one cuts force rectangular coefficient support

Mixing two isolating probes in both orders turns the evaluation
minor into a coefficient minor. Neither mixed term can vanish,
so both recombined matchings are present. The construction works
for every nonreal part of a split.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv MvPolynomial
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {P Q : Perm I}
  {U : Finset (Sites I)} {x : Bits I} {f p q : Poly (Sites I)} {n : ℕ}

def Minor (f : Poly (Sites I)) (U : Finset (Sites I)) :=
  ∀ z w, eval (pt (mix U z w)) f * eval (pt (mix U w z)) f =
    eval (pt z) f * eval (pt w) f

def Rectangle (A : Finset (Perm I)) (c : Perm I → ℂ) (U : Finset (Sites I)) :=
  ∀ P ∈ A, ∀ Q ∈ A, ∃ T ∈ A, ∃ V ∈ A, Splice U P Q T ∧ Splice U Q P V ∧
    c T * c V = c P * c Q

theorem product_minor (bp : Based (pt x) p) (bq : Based (pt x) q) (h : Thin (p*q)) :
    Minor (p*q) p.vars := by
  have d := disjointThin bp bq h
  have separate (z w : Bits I) :
      eval (pt (mix p.vars z w)) (p*q) = eval (pt z) p * eval (pt w) q := by
    rw [map_mul,onVars (p := p) (h := pt z) (by intro i hi;simp [pt,mix,hi]),
      onVars (p := q) (h := pt w) (by
        intro i hi
        simp [pt,mix,show i ∉ p.vars from fun e => disjoint_left.mp d e hi])]
  intro z w
  rw [separate,separate,map_mul,map_mul]
  ring

variable [Fintype I]

theorem rectangle (a : Chart E) (e : Expansion E f) (closed : ∀ T ∈ e.s, internal T U)
    (m : Minor f U) : Rectangle e.s e.a U := by
  intro P hp Q hq
  obtain ⟨z,u⟩ := probe a (e.ok _ hp)
  obtain ⟨w,v⟩ := probe a (e.ok _ hq)
  have eq := m z w
  rw [u.value e hp,v.value e hq] at eq
  have nz := eq.trans_ne (mul_ne_zero (e.active _ hp) (e.active _ hq))
  obtain ⟨T,t,b,et⟩ := mixed_value e closed hp hq u v (left_ne_zero_of_mul nz)
  obtain ⟨V,k,r,ev⟩ := mixed_value e closed hq hp v u (right_ne_zero_of_mul nz)
  exact ⟨T,t,V,k,b,r,by rwa [et,ev] at eq⟩

theorem part_rectangle (a : Chart E) (e : Expansion E f) (t : Thin f)
    (b : Based (pt x) f) (u : Part (pt x) f p) (hp : P ∈ e.s) (hx : fits P x) :
    (∀ T ∈ e.s, internal T p.vars) ∧ Rectangle e.s e.a p.vars ∧
      ∃ Q ∈ e.s, ∃ r, Sum.inr r ∈ p.vars ∧ Q r ≠ P r := by
  obtain ⟨bp,ne,q,k⟩ := u
  have bq : Based (pt x) q := by
    unfold Based at *
    rwa [k,map_mul,bp,one_mul] at b
  subst f
  have ok (T) (m : T ∈ e.s) := e.cut a bp bq t m
  exact ⟨ok,rectangle a e ok (product_minor bp bq t),e.switch a bp bq t ne hp hx⟩

theorem split_rectangles (a : Chart E) (e : Expansion E f) (t : Thin f)
    (h : Split (pt x) f n) :
    ∃ (P : Perm I) (U : Fin n → Finset (Sites I)), Cuts E e.s P U ∧ ∀ i, Rectangle e.s e.a (U i) := by
  obtain ⟨P,hp,hx⟩ := e.compatible x (by rw [show eval (pt x) f = 1 from h.base];exact one_ne_zero)
  obtain ⟨g,hg,d⟩ := h.parts t
  have localCuts (i) := part_rectangle a e t h.base (hg i) hp hx
  exact ⟨P,fun i => (g i).vars,⟨hp,e.ok,d,fun T m i => (localCuts i).1 T m,
    fun i => (localCuts i).2.2⟩,fun i => (localCuts i).2.1⟩

assert_kernel_only rectangle
assert_kernel_only split_rectangles
end
end TetraStereo.Clar.Hex.Strip
