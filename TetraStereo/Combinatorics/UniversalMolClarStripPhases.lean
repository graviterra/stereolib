import TetraStereo.Combinatorics.UniversalMolClarStripCoefficients

/-! # A genuinely complex coefficient ratio on every chain

Probe the reference matching on the complement of a cut. The
remaining evaluations involve only coefficients of matchings
that agree with the reference outside. If all their ratios were
real, the normalized polynomial factor on the cut would be real.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {P : Perm I}
  {U : Finset (Sites I)} {x z : Bits I} {f p : Poly (Sites I)} {n : ℕ}

def Phase (A : Finset (Perm I)) (c : Perm I → ℂ) (P : Perm I) (U : Finset (Sites I)) :=
  ∃ T ∈ A, FixedOff P U T ∧ conj (c T / c P) ≠ c T / c P

theorem fixed_probe (e : Expansion E f) (hp : P ∈ e.s) (u : Probe E P z)
    (closed : ∀ T ∈ e.s, internal T U) (w : Bits I) {T} (t : T ∈ e.s)
    (h : fits T (mix U w z)) : FixedOff P U T := by
  have comp (V) (v : V ∈ e.s) : internal V Uᶜ := by
    intro r
    rw [mem_compl,mem_compl,closed V v r]
  intro r m
  refine u.local (e.ok _ hp) (e.ok _ t) (comp P hp) (comp T t) (fun s k => ?_) r
    (mem_compl.mpr m)
  have n := mem_compl.mp k
  simpa only [mix,if_neg n,if_neg (mt (closed T t s).mp n)] using h s

theorem probe_real (e : Expansion E f) (hp : P ∈ e.s) (u : Probe E P z)
    (closed : ∀ T ∈ e.s, internal T U) (real : ¬Phase e.s e.a P U) (w : Bits I) :
    conj (eval (pt (mix U w z)) f / e.a P) = eval (pt (mix U w z)) f / e.a P := by
  rw [e.value,sum_div,map_sum]
  apply sum_congr rfl
  intro T t
  by_cases h : fits T (mix U w z)
  · rw [if_pos h]
    exact by_contra fun k => real ⟨T,t,fixed_probe e hp u closed w t h,k⟩
  rw [if_neg h,zero_div,map_zero]

theorem part_phase (a : Chart E) (e : Expansion E f) (t : Thin f)
    (b : Based (pt x) f) (part : Part (pt x) f p) (hp : P ∈ e.s) :
    Phase e.s e.a P p.vars := by
  obtain ⟨bp,ne,q,eq⟩ := part
  have bq : Based (pt x) q := by
    unfold Based at *
    rwa [eq,map_mul,bp,one_mul] at b
  subst f
  by_contra bad
  obtain ⟨z,u⟩ := probe a (e.ok _ hp)
  have closed (T) (h : T ∈ e.s) := e.cut a bp bq t h
  let k := eval (pt z) q / e.a P
  have nz : k ≠ 0 := by
    have h := (u.value e hp).trans_ne (e.active _ hp)
    rw [map_mul] at h
    exact div_ne_zero (right_ne_zero_of_mul h) (e.active _ hp)
  have all (w : Bits I) : conj (eval (pt w) p * k) = eval (pt w) p * k := by
    have d := disjointThin bp bq t
    have fact : eval (pt (mix p.vars w z)) (p*q) / e.a P = eval (pt w) p * k := by
      rw [map_mul,onVars (p := p) (h := pt w) (by intro i hi;simp [pt,mix,hi]),
        onVars (p := q) (h := pt z) (by
          intro i hi
          simp [pt,mix,show i ∉ p.vars from fun g => disjoint_left.mp d g hi]),mul_div_assoc]
    rw [← fact,probe_real e hp u closed bad]
  have kr := all x
  rw [show eval (pt x) p = 1 from bp,one_mul] at kr
  have tp : Thin p := Thin.right (by rwa [mul_comm]) bq bp
  have ht : Thin (bar p) := fun i => by rw [degBar];exact tp i
  apply ne
  apply corners_ext ht tp
  intro w
  have r := all w
  rw [map_mul,kr] at r
  rw [evalBar (realGrid (point_grid w))]
  exact mul_right_cancel₀ nz r

theorem split_phases (a : Chart E) (e : Expansion E f) (t : Thin f)
    (h : Split (pt x) f n) :
    ∃ (P : Perm I) (U : Fin n → Finset (Sites I)), Cuts E e.s P U ∧
      ∀ i, Rectangle e.s e.a (U i) ∧ Phase e.s e.a P (U i) := by
  obtain ⟨P,hp,hx⟩ := e.compatible x (by rw [show eval (pt x) f = 1 from h.base];exact one_ne_zero)
  obtain ⟨g,hg,d⟩ := h.parts t
  have localCuts (i) := part_rectangle a e t h.base (hg i) hp hx
  exact ⟨P,fun i => (g i).vars,⟨hp,e.ok,d,fun T m i => (localCuts i).1 T m,
    fun i => (localCuts i).2.2⟩,fun i => ⟨(localCuts i).2.1,part_phase a e t h.base (hg i) hp⟩⟩

assert_kernel_only part_phase
assert_kernel_only split_phases
end
end TetraStereo.Clar.Hex.Strip
