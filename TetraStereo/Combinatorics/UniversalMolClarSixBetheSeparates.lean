import TetraStereo.Combinatorics.UniversalMolClarSixBetheContacts

/-! # Recovery at any 2n−3 distinct positions on the second line
-/
namespace TetraStereo.Clar.Six.Bethe
open Finset Curve
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Menu Polynomial Quantum Inertia
variable {J H : Type*} [Fintype H]
  {R : H → Dial} {F : (J → ℂ) →ₗ[ℂ] Vector H} {a k : ℕ}
  {S : Finset ℝ} {x y : J → ℂ}

theorem extract (u : k ≤ S.card) :
    ∃ t : Fin k → ℝ, Function.Injective t ∧ ∀ i, t i ∈ S := by
  obtain ⟨T,w,q⟩ := exists_subset_card_eq u
  let e := (equivFinOfCardEq q).symm
  exact ⟨fun i => e i,Subtype.val_injective.comp e.injective,fun i => w (e i).property⟩

theorem pad (u : S.card ≤ k) :
    ∃ t : Fin k → ℝ, ∀ z ∈ S, z ∈ Set.range t := by
  let j : S → Fin k := (Fin.castLE u) ∘ (equivFinOfCardEq (s := S) rfl)
  have v : Function.Injective j :=
    (show Function.Injective (Fin.castLE u) from fun _ _ h => Fin.ext
      (congrArg (fun i : Fin k => i.val) h)).comp (Equiv.injective _)
  exact ⟨Function.extend j Subtype.val (fun _ => 0),fun z h =>
    ⟨j ⟨z,h⟩,v.extend_apply _ _ _⟩⟩

variable [Fintype J]

theorem Fits.separates (w : Fits R F (a+2)) (h : RealProducts (F x) (F y))
    {t : Fin (2*a+1) → ℝ} (i : Function.Injective t)
    (e : ∀ j, probability R (shiftedPoint (t j)) (F x) =
      probability R (shiftedPoint (t j)) (F y)) :
    gram (vector (F x)) = gram (vector (F y)) := by
  obtain ⟨P,p,u⟩ := w.low x
  obtain ⟨Q,q,v⟩ := w.low y
  have z := lines (P := P) (Q := Q) (n := a) (by omega) (by omega)
    (point_inj _) i
    (fun j => by
      rw [u,v]
      exact probability_eq R (base_neg j) (h _ (basis_real R (point j) (fun _ => false))))
    (fun j => by rw [u,v]; exact (shift_iff R (t j) _ _).mp (e j))
  obtain ⟨c,m,r⟩ := proportional z.1 z.2
  have d : x = c • y := by
    apply w.reads.injective
    funext s
    change scan R F x s = scan R F (c • y) s
    rw [map_smul,Pi.smul_apply,smul_eq_mul,←u,←v,r,eval_mul,eval_C]
  rw [d,map_smul,Support.phase_gram _ m]

assert_kernel_only Fits.separates
end
end TetraStereo.Clar.Six.Bethe
