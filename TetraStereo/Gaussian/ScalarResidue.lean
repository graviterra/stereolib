import TetraStereo.Gaussian.ScalarDigits
import TetraStereo.Gaussian.ScalarFractions
import TetraStereo.Gaussian.HatField

/-!
# Graviterra — ordinary scalar multiplication on a finite-alphabet quotient

For each alphabet we require annihilation by a power of two and require
that every fixed nonzero integer have vanishing normalized kernel length.
We construct ordinary multiplication by the entire dyadic field.
-/

noncomputable section
namespace Graviterra.Dyadic

open Function Hat

variable {n : ℕ} {A : Type} [Ring A]

lemma cast_mod (h : ((2^n : ℕ) : A) = 0) (a : ℕ) :
    ((a % 2^n : ℕ) : A) = (a : A) := by
  have e := congrArg (fun b : ℕ => (b : A)) (Nat.mod_add_div a (2^n))
  simpa only [Nat.cast_add,Nat.cast_mul,h,zero_mul,add_zero] using e

def residueMap (h : ((2^n : ℕ) : A) = 0) : Res n →+* A where
  toFun a := a.val
  map_one' := by
    have e : ((1 : Res n).val : A) = ↑((1 : ℕ) % (2^n)) := by
      simpa using congrArg (fun k : ℕ => (k : A)) (ZMod.val_natCast (2^n) 1)
    rw [e,cast_mod h,Nat.cast_one]
  map_zero' := by rw [ZMod.val_zero,Nat.cast_zero]
  map_add' _ _ := by rw [ZMod.val_add,cast_mod h,Nat.cast_add]
  map_mul' _ _ := by rw [ZMod.val_mul,cast_mod h,Nat.cast_mul]

lemma unit_end {V : Type} [AddCommGroup V] (L : AddMonoid.End V) (h : Bijective L) :
    IsUnit L := by
  let e := AddEquiv.ofBijective L h
  refine ⟨⟨L,e.symm.toAddMonoidHom,?_,?_⟩,rfl⟩
  · exact AddMonoidHom.ext fun x => e.apply_symm_apply x
  exact AddMonoidHom.ext fun x => e.symm_apply_apply x

lemma bij_end {V : Type} [AddCommGroup V] {L : AddMonoid.End V} (h : IsUnit L) :
    Bijective L := by
  obtain ⟨e,rfl⟩ := h
  have h₁ : LeftInverse (e⁻¹.val : V → V) (e.val : V → V) :=
    fun x => DFunLike.congr_fun e.inv_val x
  have h₂ : RightInverse (e⁻¹.val : V → V) (e.val : V → V) :=
    fun x => DFunLike.congr_fun e.val_inv x
  exact ⟨h₁.injective,h₂.surjective⟩

structure Alphabet (S : Hat.System) where
  depth : ℕ → ℕ
  exponent : ∀ n, ((2^(depth n) : ℕ) : AddMonoid.End (S.V n)) = 0
  good : CharZeroDefect S

variable {S : Hat.System} (B : Alphabet S)

def stage : Int2 →+* Operators S :=
  Pi.ringHom fun n => (residueMap (B.exponent n)).comp (ev (B.depth n))

def integral : Int2 →+* AddMonoid.End (Space S) := (liftEnd S).comp (stage B)

theorem integral_unit (x : Int2) (hx : x ≠ 0) : IsUnit (integral B x) := by
  obtain ⟨k,hk⟩ := witness hx
  choose r hr using cofactor hk
  let W : Operators S := fun n => residueMap (B.exponent n) (r (B.depth n))
  have h₁ : stage B x * W = ((2^k : ℕ) : Operators S) := by
    funext n
    change residueMap (B.exponent n) (ev _ x) * residueMap (B.exponent n) (r _) = ↑(2^k : ℕ)
    rw [← map_mul,hr,map_natCast]
  have h₂ : W * stage B x = ((2^k : ℕ) : Operators S) := by
    funext n
    change residueMap (B.exponent n) (r _) * residueMap (B.exponent n) (ev _ x) = ↑(2^k : ℕ)
    rw [← map_mul,mul_comm,hr,map_natCast]
  have hc : Bijective (↑(2^k : ℕ) : AddMonoid.End (Space S)) := by
    have he : (((2^k : ℕ) : ℤ) : AddMonoid.End (Space S)) = ↑(2^k : ℕ) :=
      AddMonoidHom.ext fun x => show ((2^k : ℕ) : ℤ) • x = (2^k : ℕ) • x from
        natCast_zsmul x _
    rw [← he]
    exact int_bijective S B.good _ (Int.natCast_ne_zero.mpr (pow_ne_zero _ (by decide)))
  have ha : Bijective (integral B x * liftEnd S W) := by
    change Bijective (liftEnd S (stage B x) * liftEnd S W)
    rw [← map_mul,h₁,map_natCast]
    exact hc
  have hb : Bijective (liftEnd S W * integral B x) := by
    change Bijective (liftEnd S W * liftEnd S (stage B x))
    rw [← map_mul,h₂,map_natCast]
    exact hc
  apply unit_end
  exact ⟨fun _ _ he => hb.1 (congrArg (liftEnd S W) he),fun y =>
    let ⟨v,hv⟩ := ha.2 y
    ⟨liftEnd S W v,hv⟩⟩

def ordinary : Field2 →+* AddMonoid.End (Space S) :=
  (Hat.extend_scalars Field2 (integral B) (fun x hx => bij_end (integral_unit B x hx))).choose

theorem ordinary_base (x : Int2) :
    ordinary B (algebraMap Int2 Field2 x) = integral B x :=
  (Hat.extend_scalars Field2 (integral B) (fun a ha => bij_end (integral_unit B a ha))).choose_spec x

theorem ordinary_bij (x : Field2) (h : x ≠ 0) : Bijective (ordinary B x) :=
  bij_end (IsUnit.map (ordinary B) h.isUnit)

#print axioms integral_unit
#print axioms ordinary
#print axioms ordinary_base
#print axioms ordinary_bij

end Graviterra.Dyadic
end
