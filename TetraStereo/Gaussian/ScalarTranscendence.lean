import TetraStereo.Gaussian.ShearDyadicUniversal
import TetraStereo.Gaussian.ScalarVisible
import Mathlib.RingTheory.Algebraic.Defs

/-!
# Graviterra — algebraic targets cannot be conjugate to the shear

No extension of ranks is assumed for the conjugator. It merely fixes the
indicated old graphs. The obstruction applies to the visible part of
any central field action and to every ordinary algebraic target.
-/

noncomputable section
namespace Graviterra.Gaussian

open Function Hat Shear ScalarTerms ScalarTable Polynomial

section
variable {A : Type} [Ring A] {K : Type} [Field K]

theorem transport_eval (f : K →+* A) {L x y : A}
    (hc : ∀ a, L * f a = f a * L) (h : L * x = y * L) (p : K[X]) :
    L * p.eval₂ f x = p.eval₂ f y * L := by
  have pow (n : ℕ) : L * x^n = y^n * L := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_succ,← mul_assoc,ih,mul_assoc,h,mul_assoc]
  rw [eval₂_eq_sum_range,eval₂_eq_sum_range,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [← mul_assoc,hc,mul_assoc,pow,mul_assoc]
end

variable {I : Type} [Fintype I] [Nonempty I] {u : Ultrafilter ℕ}
  {hu : (u : Filter ℕ) ≤ Filter.atTop} [Module ℚ (V I u hu)]
  {K E : Type} [Field K] [Field E] [Algebra K E]

theorem necessary (f : E →+* AddMonoid.End (V I u hu))
    (central : ∀ a : K, Central (ambient (model I u hu)) (f (algebraMap K E a)))
    (seen : ∀ a : K, (observed I u hu).has (ScalarTerms.graph (f (algebraMap K E a))))
    {c : E} (h : SameOldOrbit (observed I u hu) (shear I u hu) (f c)) :
    Transcendental K c := by
  rintro ⟨p,hp,hc⟩
  obtain ⟨J,hj,fix⟩ := h
  let L : AddMonoid.End (V I u hu) := J.toLinearMap.toAddMonoidHom
  let g := f.comp (algebraMap K E)
  have comm (a) : L * g a = g a * L := by
    apply AddMonoidHom.ext
    intro x
    exact ((fix (seen a) (ScalarLift.pair x (g a x))).mp rfl).symm
  have conj : L * shear I u hu = f c * L := AddMonoidHom.ext hj
  have eq := transport_eval (A := AddMonoid.End (V I u hu)) (L := L)
    (x := shear I u hu) (y := f c) g comm conj p
  have ev : p.eval₂ g (f c) = 0 := by
    change p.eval₂ (f.comp (algebraMap K E)) (f c) = 0
    rw [← hom_eval₂]
    change f (aeval c p) = 0
    rw [hc,_root_.map_zero]
  rw [ev] at eq
  have bij := central_polynomial I u hu g central p hp
  letI := space_nontrivial (model I u hu)
  obtain ⟨v,hv⟩ := exists_ne (0 : V I u hu)
  obtain ⟨w,hw⟩ := bij.2 v
  have hz : J (p.eval₂ g (shear I u hu) w) = 0 := DFunLike.congr_fun eq w
  rw [hw] at hz
  exact hv (J.injective (hz.trans J.map_zero.symm))

variable (I u hu)
theorem visible_transcendental {c : Dyadic.Field2}
    (h : SameOldOrbit (observed I u hu) (shear I u hu) (action I u hu c)) :
    Transcendental (visible I u hu) c := by
  apply necessary (action I u hu) (fun _ => central_ordinary I u hu _) _ h
  exact fun a => (visible_iff I u hu a.val).mp a.property

#print axioms transport_eval
#print axioms necessary
#print axioms visible_transcendental

end Graviterra.Gaussian
end
