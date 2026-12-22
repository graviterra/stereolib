import TetraStereo.Gaussian.HatArithmeticCoefficient
import TetraStereo.Gaussian.HatArithmeticRational
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Graviterra — counting coefficient fields while fixing the ordinary field

A nonzero scalar of zero residue gives two independent choices of lift
for every member of an algebraically independent family. Different choices
cannot belong to a common subfield. With continuum many generators this
attains the powerset bound for a ring of size at most continuum.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Coefficient

open Function IsLocalRing Cardinal
open scoped Cardinal

variable {R F : Type} [CommRing R] [Field F] (f : F →+* R)

abbrev Choices := {A : Subring R // Maximal FieldIn A ∧ f.range ≤ A}

theorem fields_bound (hc : #R ≤ 𝔠) : #(Choices f) ≤ 2 ^ 𝔠 := by
  let inclusion : Choices f → Set R := fun b => (b.val : Set R)
  have h : Injective inclusion := fun _ _ e => Subtype.ext (SetLike.coe_injective e)
  apply (mk_le_of_injective h).trans
  rw [mk_set]
  exact power_le_power_left two_ne_zero hc

variable [IsLocalRing R]

theorem fields_count (hc : #R ≤ 𝔠) (x : (ℕ → Bool) → R)
    (h : letI := ((residue R).comp f).toAlgebra
         AlgebraicIndependent F (fun i => residue R (x i)))
    {e : R} (he : e ≠ 0) (hz : residue R e = 0) :
    #(Choices f) = 2 ^ 𝔠 := by
  let X (b : (ℕ → Bool) → Bool) (s : ℕ → Bool) := x s + if b s then e else 0
  have hs (b : (ℕ → Bool) → Bool) (s : ℕ → Bool) : residue R (X b s) = residue R (x s) := by
    cases hb : b s <;> simp [X,hb,hz]
  have make (b : (ℕ → Bool) → Bool) : ∃ A : Choices f, ∀ s, X b s ∈ A.val := by
    have ht : (fun s => residue R (X b s)) = (fun s => residue R (x s)) := funext (hs b)
    obtain ⟨g,_,hg⟩ := rational_field f (X b) (by rw [ht]; exact h)
    obtain ⟨A,hA,hm⟩ := maximal_exists _ (field_range g)
    have hl : f.range ≤ A := by
      rintro _ ⟨a,rfl⟩
      exact hA ⟨_,(hg (MvPolynomial.C a)).trans (MvPolynomial.eval₂Hom_C _ _ _)⟩
    exact ⟨⟨A,hm,hl⟩,fun s => hA ⟨_,(hg (MvPolynomial.X s)).trans
      (MvPolynomial.eval₂Hom_X' _ _ _)⟩⟩
  choose A hA using make
  have hi : Injective A := by
    intro b c hbc
    funext s
    have hm : X c s ∈ (A b).val := by rw [hbc]; exact hA c s
    have eq : X b s = X c s := congrArg Subtype.val
      (reduction_injective (A b).val (A b).property.1.1
        (a₁ := ⟨X b s,hA b s⟩) (a₂ := ⟨X c s,hm⟩) ((hs b s).trans (hs c s).symm))
    cases hb : b s <;> cases hc' : c s <;> simp [X,hb,hc',he] at eq ⊢
  apply le_antisymm (fields_bound f hc)
  have hcard : #((ℕ → Bool) → Bool) = 2 ^ 𝔠 := by
    simp only [mk_arrow,mk_nat,mk_bool,lift_id,two_power_aleph0]
  exact hcard.symm.trans_le (mk_le_of_injective hi)

#print axioms fields_bound
#print axioms fields_count

end Graviterra.Hat.Arithmetic.Coefficient
