import TetraStereo.Combinatorics.UniversalMolClarSixBetheSeparates

/-! # Exact Hamming distance after all real product probabilities
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Quantum Inertia
variable {J H : Type*} [Fintype H]

def ties (R : H → Dial) (S : Finset ℝ) (f g : Vector H) :=
  S.filter fun z => probability R (shiftedPoint z) f = probability R (shiftedPoint z) g

def distance (R : H → Dial) (S : Finset ℝ) (f g : Vector H) :=
  (S.filter fun z => probability R (shiftedPoint z) f ≠ probability R (shiftedPoint z) g).card

theorem partition (R : H → Dial) (S : Finset ℝ) (f g : Vector H) :
    (ties R S f g).card + distance R S f g = S.card :=
  card_filter_add_card_filter_not _

variable [Fintype J]
  {R : H → Dial} {F : (J → ℂ) →ₗ[ℂ] Vector H} {a : ℕ}
  {S : Finset ℝ} {x y : J → ℂ}

theorem Fits.lower (w : Fits R F (a+2)) (S : Finset ℝ)
    (h : RealProducts (F x) (F y)) (d : gram (vector (F x)) ≠ gram (vector (F y))) :
    S.card - 2*a ≤ distance R S (F x) (F y) := by
  by_contra! v
  have p := partition R S (F x) (F y)
  obtain ⟨t,i,u⟩ := extract (S := ties R S (F x) (F y)) (k := 2*a+1) (by omega)
  exact d (w.separates h i fun j => (mem_filter.mp (u j)).2)

theorem Fits.attained (w : Fits R F (a+2)) (b : RealBasis F) (S : Finset ℝ) :
    ∃ x y, Rivals (F x) (F y) ∧ distance R S (F x) (F y) = S.card - 2*a := by
  obtain ⟨T,u,q⟩ := exists_subset_card_eq (min_le_left S.card (2*a))
  obtain ⟨t,e⟩ := pad (S := T) (k := 2*a) (by omega)
  obtain ⟨x,y,r,g⟩ := w.rivals b t
  have d : T ⊆ ties R S (F x) (F y) :=
    fun z h => mem_filter.mpr ⟨u h,(g z).mpr (e z h)⟩
  have l := w.lower S (real_agree r) r.different
  have k := card_le_card d
  have p := partition R S (F x) (F y)
  exact ⟨x,y,r,by omega⟩

def Distances (F : (J → ℂ) →ₗ[ℂ] Vector H) (R : H → Dial) (S : Finset ℝ) : Set ℕ :=
  {k | ∃ x y, energy (vector (F x)) = 1 ∧ energy (vector (F y)) = 1 ∧
    gram (vector (F x)) ≠ gram (vector (F y)) ∧ RealProducts (F x) (F y) ∧
    distance R S (F x) (F y) = k}

theorem Fits.minimum_distance (w : Fits R F (a+2)) (b : RealBasis F) (S : Finset ℝ) :
    IsLeast (Distances F R S) (S.card - 2*a) := by
  obtain ⟨x,y,r,h⟩ := w.attained b S
  refine ⟨⟨x,y,r.left,r.right,r.different,real_agree r,h⟩,?_⟩
  rintro _ ⟨u,v,_,_,d,e,rfl⟩
  exact w.lower S e d

assert_kernel_only Fits.minimum_distance
end
end TetraStereo.Clar.Six.Bethe
