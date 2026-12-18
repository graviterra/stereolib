import TetraStereo.Combinatorics.UniversalMolClarTorusSparse
import TetraStereo.Combinatorics.UniversalMolClarTorusSigns

/-! # Counting real rays with any pattern of zero coordinates

Fix one active label. The remaining signs are free and every ray
with a real representative has exactly one such sign pattern.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Quantum
open Quantum.Spectral (density density_apply)
variable {h : ℕ} {w : Label h → ℂ}

def realFiber (w : Label h → ℂ) : Set (Matrix (State h) (State h) ℂ) :=
  {M | M ∈ pureSet w ∧
    ∃ f : State h → ℂ, (∀ x, conj (f x) = f x) ∧ M = density (vector f)}

theorem adjust_real (a : Active w) (p : Others a → Bool) (s : Label h) :
    conj (adjust a (polarity ∘ p) s) = adjust a (polarity ∘ p) s := by
  unfold adjust
  split
  · split
    · rw [map_mul,Function.comp_apply,polarity_real,modulus_real]
    · exact modulus_real _ _
  exact map_zero _

def signedPoint (a : Active w) (p : Others a → Bool) : realFiber w :=
  ⟨(assemble a (polarity ∘ p)).val,(assemble a (polarity ∘ p)).property,
    _,combination_real (adjust_real a p),rfl⟩

theorem must_be_real (a : Active w) (u : Variables a) (f : State h → ℂ)
    (r : ∀ x, conj (f x) = f x)
    (e : (assemble a u).val = density (vector f)) (s : Others a) :
    conj (u s).val = (u s).val := by
  have t := Matrix.ext_iff.mpr e (corner s.val.val) (corner a.val)
  change density (vector (superpose (adjust a u))) _ _ = _ at t
  simp only [density_apply,Inertia.gram,Fintype.sum_unique,vector] at t
  rw [superpose_at _ (corner_ne a.val),superpose_at _ (corner_ne s.val.val),
    adjust_at,adjust_other,map_mul,modulus_real,code_real,r] at t
  have k := congrArg (starRingEnd ℂ) t
  simp only [map_mul,modulus_real,code_real,r] at k
  have no := mul_ne_zero (modulus_ne a) (corner_ne a.val)
  exact mul_right_cancel₀ (modulus_ne s.val) (mul_right_cancel₀ (corner_ne s.val.val)
    (mul_left_cancel₀ no (k.trans t.symm)))

theorem signed_bijective (a : Active w) : Function.Bijective (signedPoint a) := by
  constructor
  · intro p q e
    have t : assemble a (polarity ∘ p) = assemble a (polarity ∘ q) :=
      Subtype.ext (congrArg (fun z : realFiber w => z.val) e)
    exact funext fun s => polarity_injective (congrFun (assemble_injective a t) s)
  rintro ⟨M,m,f,r,e⟩
  obtain ⟨u,t⟩ := assemble_surjective a ⟨M,m⟩
  have k : (assemble a u).val = M := congrArg Subtype.val t
  choose p q using fun s => real_phase (u s) (must_be_real a u f r (k.trans e) s)
  have eq : polarity ∘ p = u := funext q
  exact ⟨p,Subtype.ext (show (assemble a (polarity ∘ p)).val = M by rwa [eq])⟩

theorem active_real_count (a : Active w) : Nat.card (realFiber w) = 2^(count w-1) := by
  let e := Equiv.ofBijective _ (signed_bijective a)
  rw [← Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_bool,
    others_count]

assert_kernel_only signed_bijective
assert_kernel_only active_real_count
end
end TetraStereo.Clar.Torus
