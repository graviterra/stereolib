import TetraStereo.Combinatorics.UniversalMolClarSixBetheSharp

/-! # Matching targets and unrestricted pure competitors on the shifted line
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Quantum Inertia Matching Support
variable {I : Type*} [Fintype I] [DecidableEq I]
  {R : Sites I → Dial} {E : I → I → Prop} {a : ℕ}

omit [DecidableEq I] in
theorem span_real (E : I → I → Prop) : RealBasis (spanMap E) := by
  intro x s
  change conj (synthesize (E := E) (fun i => (x i : ℂ)) s) = _
  simp only [synthesize,map_sum,map_mul,Star.bond_real,Complex.conj_ofReal]
  rfl

theorem span_fits (c : Chart E) (q : Fintype.card (Drawing E) = a+2) :
    ∃ R, Fits R (spanMap E) (a+2) :=
  fits (F := spanMap E) (synthesize_inj c) q (by omega)

def Sufficient (E : I → I → Prop) (R : Sites I → Dial) (S : Finset ℝ) :=
  ∀ f g : Bits I → ℂ, Drawn E (vector f) → Six.Products (vector f) (vector g) →
    (∀ z ∈ S, Six.probe (Product.effect (initial R (shiftedPoint z))) (gram (vector f)) =
      Six.probe (Product.effect (initial R (shiftedPoint z))) (gram (vector g))) →
      gram (vector f) = gram (vector g)

omit [Fintype I] [DecidableEq I] in
theorem transfer {H : Type*} {i j : Fintype H} {f g : H → ℂ}
    (r : @Rivals H i f g) : @Rivals H j f g := by
  rwa [Subsingleton.elim j i]

theorem matching_iff (c : Chart E) (w : Fits R (spanMap E) (a+2)) (S : Finset ℝ) :
    Bethe.Sufficient E R S ↔ 2*a+1 ≤ S.card := by
  constructor
  · intro h
    by_contra! m
    obtain ⟨x,y,r,e⟩ := w.insufficient (span_real E) (S := S) (by omega)
    have v : Rivals (spanMap E x) (spanMap E y) := transfer r
    refine v.different (h _ _ (drawn_target x) v.products fun z u => ?_)
    rw [probe_product,probe_product]
    exact e z u
  intro u f g d h e
  have k := d.confine_x c (have_z h) (have_x h)
  obtain ⟨x,rfl⟩ := drawn_vector.mp d
  obtain ⟨y,rfl⟩ := drawn_vector.mp k
  refine w.sufficient (x := x) (y := y) (fun _ t => real_data h t) u fun z m => ?_
  simpa only [probe_product] using e z m

def AmbientDistances (E : I → I → Prop) (R : Sites I → Dial) (S : Finset ℝ) : Set ℕ :=
  {k | ∃ f g : Bits I → ℂ, Drawn E (vector f) ∧ Six.Products (vector f) (vector g) ∧
    gram (vector f) ≠ gram (vector g) ∧ distance R S f g = k}

theorem matching_distance (c : Chart E) (w : Fits R (spanMap E) (a+2)) (S : Finset ℝ) :
    IsLeast (AmbientDistances E R S) (S.card - 2*a) := by
  obtain ⟨x,y,r,e⟩ := w.attained (span_real E) S
  have v : Rivals (spanMap E x) (spanMap E y) := transfer r
  refine ⟨⟨_,_,drawn_target x,v.products,v.different,e⟩,?_⟩
  rintro _ ⟨f,g,d,h,k,rfl⟩
  have m := d.confine_x c (have_z h) (have_x h)
  obtain ⟨x,rfl⟩ := drawn_vector.mp d
  obtain ⟨y,rfl⟩ := drawn_vector.mp m
  exact w.lower (x := x) (y := y) S (fun _ t => real_data h t) k

assert_kernel_only matching_iff
assert_kernel_only matching_distance
end
end TetraStereo.Clar.Six.Bethe
