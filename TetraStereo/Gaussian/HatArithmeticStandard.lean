import TetraStereo.Gaussian.HatArithmeticIntegral
import TetraStereo.Gaussian.ScalarDyadic
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Graviterra — recovering the dyadic integers by standard residues

Taking the unique eventual residue at each fixed precision defines a
surjective homomorphism from the intrinsic ring of integral classes to
the compatible dyadic residues. Its kernel is the intersection of all
standard powers of two times that ring.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

open Filter Function Graviterra.Dyadic

section Standard

variable (u : Ultrafilter ℕ)

lemma fixed_exists (a : ℕ → ℤ) (m : ℕ) :
    ∃ z : Res m, ∀ᶠ i in u, (a i : Res m) = z := by
  apply (Ultrafilter.eventually_exists_iff (f := u) (P := fun z i => (a i : Res m) = z)).mp
  exact Eventually.of_forall fun i => ⟨_,rfl⟩

def fixed (a : ℕ → ℤ) (m : ℕ) := (fixed_exists u a m).choose

lemma fixed_eventually (a : ℕ → ℤ) (m : ℕ) :
    ∀ᶠ i in u, (a i : Res m) = fixed u a m := (fixed_exists u a m).choose_spec

lemma fixed_residue_iff (a : ℕ → ℤ) (m : ℕ) (z : Res m) :
    fixed u a m = z ↔ ∀ᶠ i in u, (a i : Res m) = z := by
  refine ⟨fun h => h ▸ fixed_eventually u a m,fun h => ?_⟩
  obtain ⟨i,hi,hi'⟩ := ((fixed_eventually u a m).and h).exists
  exact hi.symm.trans hi'

def standardPart : (ℕ → ℤ) →+* Int2 where
  toFun a := ⟨fixed u a,by
    intro m n h
    obtain ⟨i,hi,hj⟩ := ((fixed_eventually u a m).and (fixed_eventually u a n)).exists
    rw [← hj,← hi,map_intCast]⟩
  map_one' := by
    apply Graviterra.Dyadic.ext
    intro m
    apply (fixed_residue_iff u 1 m _).mpr
    exact Eventually.of_forall fun _ => Int.cast_one
  map_zero' := by
    apply Graviterra.Dyadic.ext
    intro m
    apply (fixed_residue_iff u 0 m _).mpr
    exact Eventually.of_forall fun _ => Int.cast_zero
  map_add' a b := by
    apply Graviterra.Dyadic.ext
    intro m
    apply (fixed_residue_iff u (a+b) m (fixed u a m + fixed u b m)).mpr
    filter_upwards [fixed_eventually u a m,fixed_eventually u b m] with i hi hj
    rw [Pi.add_apply,Int.cast_add,hi,hj]
  map_mul' a b := by
    apply Graviterra.Dyadic.ext
    intro m
    apply (fixed_residue_iff u (a*b) m (fixed u a m * fixed u b m)).mpr
    filter_upwards [fixed_eventually u a m,fixed_eventually u b m] with i hi hj
    rw [Pi.mul_apply,Int.cast_mul,hi,hj]

theorem standard_zero (a : ℕ → ℤ) : standardPart u a = 0 ↔
    ∀ m : ℕ, ∀ᶠ i in u, (2:ℤ)^m ∣ a i := by
  have h (m : ℕ) : ev m (standardPart u a) = 0 ↔ ∀ᶠ i in u, (2:ℤ)^m ∣ a i := by
    rw [show ev m (standardPart u a) = fixed u a m from rfl,fixed_residue_iff]
    simp only [Res,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat]
  constructor
  · intro ha m
    rw [← h,ha,map_zero]
  intro ha
  exact Graviterra.Dyadic.ext fun m => by rw [map_zero]; exact (h m).mpr (ha m)

theorem standard_onto (hu : (u : Filter ℕ) ≤ atTop) : Surjective (standardPart u) := by
  intro x
  let a (i : ℕ) : ℤ := (ev i x).val
  refine ⟨a,Graviterra.Dyadic.ext fun m => (fixed_residue_iff u a m (ev m x)).mpr ?_⟩
  filter_upwards [(eventually_ge_atTop m).filter_mono hu] with i hi
  dsimp only [a]
  rw [Int.cast_natCast]
  exact lift_val hi x

end Standard

def infinitesimal (R : Type) [CommRing R] : Ideal R :=
  ⨅ m : ℕ, Ideal.span ({(2:R)^m} : Set R)

namespace Precision

variable {K : Type} [Field K] {u : Ultrafilter ℕ} {N : ℕ → ℕ} (P : Precision K u N)

def standardMap : P.ρ.range →+* Int2 :=
  (Ideal.Quotient.lift (RingHom.ker P.ρ.rangeRestrict) (standardPart u)
    (fun a ha => (standard_zero u a).mpr
      (P.standard a (congrArg Subtype.val (RingHom.mem_ker.mp ha))))).comp
    (RingHom.quotientKerEquivOfSurjective P.ρ.rangeRestrict_surjective).symm.toRingHom

theorem standard_apply (a : ℕ → ℤ) :
    P.standardMap (P.ρ.rangeRestrict a) = standardPart u a := by
  rw [standardMap,RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingHom.quotientKerEquivOfSurjective_symm_apply,Ideal.Quotient.lift_mk]

theorem standard_surjective (hu : (u : Filter ℕ) ≤ atTop) : Surjective P.standardMap := by
  intro x
  obtain ⟨a,rfl⟩ := standard_onto u hu x
  exact ⟨_,P.standard_apply a⟩

theorem standard_kernel : RingHom.ker P.standardMap = infinitesimal P.ρ.range := by
  ext x
  obtain ⟨a,rfl⟩ := P.ρ.rangeRestrict_surjective x
  rw [RingHom.mem_ker,P.standard_apply,standard_zero]
  simp only [infinitesimal,Submodule.mem_iInf,Ideal.mem_span_singleton]
  constructor
  · intro ha m
    obtain ⟨b,hb⟩ := P.factor a (fun _ => m) (ha m)
    refine ⟨P.ρ.rangeRestrict b,Subtype.ext ?_⟩
    change P.ρ a = (((2:P.ρ.range)^m : P.ρ.range) : K) * P.ρ b
    have he : den (fun _ => m) = (2 : ℕ → ℤ)^m := by
      funext i
      rw [den,Pi.pow_apply,Pi.ofNat_apply]
    rw [hb,he,map_pow,map_ofNat]
    rfl
  intro h m
  obtain ⟨y,hy⟩ := h m
  have he : ev m (standardPart u a) = 0 := by
    rw [← P.standard_apply,hy,map_mul,map_pow,map_ofNat,map_mul,map_pow,map_ofNat]
    have h0 : (2 : Res m)^m = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^m)
    rw [h0,zero_mul]
  have hf := (fixed_residue_iff u a m 0).mp he
  simpa only [Res,ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow,Nat.cast_ofNat] using hf

include P in
theorem recovery (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ R : Subring K, (∀ x : K, x ∈ R ↔ ∃ y : K, y^2 = 1+8*x^2) ∧
      Nonempty ((R ⧸ infinitesimal R) ≃+* Int2) := by
  refine ⟨P.ρ.range,P.integral_iff,?_⟩
  rw [← P.standard_kernel]
  exact ⟨RingHom.quotientKerEquivOfSurjective (P.standard_surjective hu)⟩

#print axioms standardPart
#print axioms standard_zero
#print axioms standard_onto
#print axioms standard_kernel
#print axioms recovery

end Precision
end Graviterra.Hat.Arithmetic
