import TetraStereo.Combinatorics.UniversalMolClarComponents
import TetraStereo.Combinatorics.UniversalMolClarLogical

/-! # Tensor cuts and prime polynomials

Freeze the complement of a site set to a corner of amplitude one.
The two resulting slices multiply to the original polynomial exactly
when the spin tensor is a product across this cut. Every prime divisor
must then belong entirely to one side.
-/
namespace TetraStereo.Clar
open Finset Equiv MvPolynomial
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {f p q : Poly (Sites I)} {x : Bits I}
  {U V : Finset (Sites I)}

def fill (U : Finset (Sites I)) (x : Bits I) (v : ↥U → Bool) : Bits I :=
  fun j => if h : j ∈ U then v ⟨j,h⟩ else x j

def slice (x : Bits I) (U : Finset (Sites I)) (f : Poly (Sites I)) :=
  rename (Subtype.val : ↥U → Sites I)
    (Quantum.chart fun v => eval (pt (fill U x v)) f)

theorem slice_eval (x z : Bits I) (U : Finset (Sites I)) (f : Poly (Sites I)) :
    eval (pt z) (slice x U f) = eval (pt (mix U z x)) f := by
  rw [slice,eval_rename]
  have eq : pt z ∘ (Subtype.val : ↥U → Sites I) = Quantum.corner (fun j : ↥U => z j) := rfl
  rw [eq,Quantum.chart_corner]
  have ex : fill U x (fun j => z j) = mix U z x := by
    funext j
    by_cases h : j ∈ U <;> simp [fill,mix,h]
  rw [ex]

theorem slice_vars (x : Bits I) (U : Finset (Sites I)) (f : Poly (Sites I)) :
    (slice x U f).vars ⊆ U := by
  intro j hj
  obtain ⟨y,_,rfl⟩ := mem_image.mp (vars_rename _ _ hj)
  exact y.property

theorem slice_thin (x : Bits I) (U : Finset (Sites I)) (f : Poly (Sites I)) :
    Thin (slice x U f) := by
  intro j
  by_cases h : j ∈ (slice x U f).vars
  · let i : ↥U := ⟨j,slice_vars _ _ _ h⟩
    unfold slice
    exact (degreeOf_rename_of_injective Subtype.val_injective i).trans_le
      (Quantum.chart_thin _ i)
  · rw [memDeg] at h
    omega

theorem mix_self (U : Finset (Sites I)) (x : Bits I) : mix U x x = x := by
  funext; simp [mix]

variable [Fintype I]
theorem mix_compl (U : Finset (Sites I)) (x z : Bits I) : mix Uᶜ x z = mix U z x := by
  funext i; by_cases h : i ∈ U <;> simp [mix,h]

omit [Fintype I] in
theorem Based.slice (b : Based (pt x) f) (U : Finset (Sites I)) :
    Based (pt x) (Clar.slice x U f) := by
  rw [Based,slice_eval,mix_self]; exact b

omit [Fintype I] in
theorem Thin.separated (tp : Thin p) (tq : Thin q) (d : Disjoint p.vars q.vars) :
    Thin (p*q) := by
  intro i
  apply (degreeOf_mul_le ..).trans
  have h := tp i
  have e := tq i
  have k : i ∈ p.vars → i ∈ q.vars → False := fun hp hq => disjoint_left.mp d hp hq
  simp only [memDeg] at k
  by_contra! bad; exact k (by omega) (by omega)

theorem splice_eval (hp : p.vars ⊆ U) (hq : q.vars ⊆ Uᶜ) (z w : Bits I) :
    eval (pt (mix U z w)) (p*q) = eval (pt z) p * eval (pt w) q := by
  rw [map_mul,onVars (p := p) (h := pt z) (by intro i hi; simp [pt,mix,hp hi]),
      onVars (p := q) (h := pt w) (by intro i hi; simp [pt,mix,mem_compl.mp (hq hi)])]

theorem ProductAcross.iff (t : Thin f) (b : Based (pt x) f) :
    ProductAcross U f ↔ f = slice x U f * slice x Uᶜ f := by
  constructor
  · rintro ⟨p,q,h⟩
    apply corners_ext t ((slice_thin _ _ _).separated (slice_thin _ _ _)
      ((disjoint_compl_right (a := U)).mono (slice_vars _ _ _) (slice_vars _ _ _)))
    intro z
    have hz := h z z
    rw [mix_self] at hz
    have hx := h x x
    rw [mix_self,show eval (pt x) f = 1 from b] at hx
    rw [map_mul,slice_eval,slice_eval,mix_compl,h,h,hz]
    calc
      _ = p z * q z * (p x * q x) := by rw [←hx, mul_one]
      _ = _ := by ring
  · intro e
    refine ⟨fun z => eval (pt z) (slice x U f),fun w => eval (pt w) (slice x Uᶜ f),?_⟩
    intro z w
    conv_lhs => rw [e]
    exact splice_eval (slice_vars _ _ _) (slice_vars _ _ _) z w

omit [Fintype I] in
theorem divisor_vars (b : f ≠ 0) (h : p ∣ f) : p.vars ⊆ f.vars := by
  obtain ⟨q,rfl⟩ := h
  intro i hi
  rw [memDeg] at hi
  rw [memDeg,degreeOf_mul_eq (left_ne_zero_of_mul b) (right_ne_zero_of_mul b)]
  omega

theorem ProductAcross.prime (t : Thin f) (b : Based (pt x) f)
    (cut : ProductAcross U f) (prime : Prime p) (dv : p ∣ f) :
    p.vars ⊆ U ∨ p.vars ⊆ Uᶜ := by
  have dp : p ∣ slice x U f * slice x Uᶜ f := ((ProductAcross.iff t b).mp cut) ▸ dv
  rcases prime.dvd_or_dvd dp with d|d
  · exact .inl ((divisor_vars (b.slice U).ne d).trans (slice_vars _ _ _))
  · exact .inr ((divisor_vars (b.slice Uᶜ).ne d).trans (slice_vars _ _ _))

assert_kernel_only ProductAcross.iff
assert_kernel_only ProductAcross.prime
end
end TetraStereo.Clar
