import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Graviterra — the ordinary dyadic field by its inverse-limit definition

An integer is a compatible family of residues modulo the powers of two.
One nonzero residue at depth k gives a uniform divisor of 2^k at every
depth. This proves integrality of the limit and will give invertibility
of the arithmetic action. We take the field of fractions.
-/

noncomputable section
namespace Graviterra.Dyadic
open Function

abbrev Res (n : ℕ) := ZMod (2^n)

def reduce {m n : ℕ} (le : m ≤ n) : Res n →+* Res m :=
  ZMod.castHom (pow_dvd_pow 2 le) (Res m)

def ring : Subring (∀ n, Res n) where
  carrier := {x | ∀ m n (le : m ≤ n), reduce le (x n) = x m}
  zero_mem' := by intro m n le; exact map_zero _
  one_mem' := by intro m n le; exact map_one _
  add_mem' := by
    intro a b ha hb m n le
    exact (map_add _ _ _).trans (congrArg₂ (· + ·) (ha m n le) (hb m n le))
  neg_mem' := by
    intro a ha m n le
    exact (map_neg _ _).trans (congrArg Neg.neg (ha m n le))
  mul_mem' := by
    intro a b ha hb m n le
    exact (map_mul _ _ _).trans (congrArg₂ (· * ·) (ha m n le) (hb m n le))

abbrev Int2 := ↥ring

def ev (n : ℕ) : Int2 →+* Res n where
  toFun x := x.val n
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

@[ext] theorem ext {x y : Int2} (h : ∀ n, ev n x = ev n y) : x = y :=
  Subtype.ext (funext h)

theorem lift_val {m n : ℕ} (le : m ≤ n) (x : Int2) :
    ((ev n x).val : Res m) = ev m x := by
  have h : reduce le (ev n x) = ev m x := x.property m n le
  rw [← h, ← map_natCast (reduce le), ZMod.natCast_zmod_val]

theorem witness {x : Int2} (hx : x ≠ 0) : ∃ k, ev k x ≠ 0 := by
  by_contra! h
  exact hx (ext fun i => (h i).trans (map_zero _).symm)

/-- No compatibility between the cofactors at different depths is required. -/
theorem cofactor {x : Int2} {k : ℕ} (h : ev k x ≠ 0) (n : ℕ) :
    ∃ r : Res n, ev n x * r = ((2^k : ℕ) : Res n) := by
  let a := ev n x
  have hg : Nat.gcd a.val (2^n) ∣ 2^k := by
    obtain ⟨j,hj,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right a.val (2^n))
    rw [he]
    apply pow_dvd_pow
    by_contra! hkj
    have hd : 2^k ∣ a.val :=
      dvd_trans (pow_dvd_pow 2 hkj.le) (he ▸ Nat.gcd_dvd_left a.val (2^n))
    apply h
    rw [← lift_val (hkj.le.trans hj) x]
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hd
  obtain ⟨d,hd⟩ := hg
  exact ⟨a⁻¹ * d,by
    change a * (a⁻¹ * ↑d) = _
    rw [← mul_assoc,ZMod.mul_inv_eq_gcd,← Nat.cast_mul,← hd]⟩

theorem torsion {x : Int2} (k : ℕ) (h : ∀ n, ((2^k : ℕ) : Res n) * ev n x = 0) :
    x = 0 := by
  apply ext
  intro m
  have hm := h (k + m)
  let a := (ev (k+m) x).val
  have hcast : ((2^k * a : ℕ) : Res (k+m)) = 0 := by
    rw [Nat.cast_mul, show (a : Res (k+m)) = ev (k+m) x from ZMod.natCast_zmod_val _]
    exact hm
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  rw [pow_add] at hd
  have ha : 2^m ∣ a := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : (0:ℕ)<2) k) hd
  rw [map_zero,← lift_val (Nat.le_add_left m k) x]
  exact (ZMod.natCast_eq_zero_iff _ _).mpr ha

instance : CharZero Int2 := by
  refine ⟨?_⟩
  intro a b h
  let m := max a b + 1
  have hm : max a b < 2^m := (Nat.lt_succ_self _).trans_le (Nat.lt_two_pow_self : m < 2^m).le
  have e := congrArg (ev m) h
  rw [map_natCast,map_natCast] at e
  have hv := congrArg ZMod.val e
  rwa [ZMod.val_natCast_of_lt ((le_max_left _ _).trans_lt hm),
       ZMod.val_natCast_of_lt ((le_max_right _ _).trans_lt hm)] at hv

instance : Nontrivial Int2 := ⟨0,1,fun e => by
  have he := congrArg (ev 1) e
  rw [map_zero,map_one] at he
  exact (by decide : (0 : Res 1) ≠ 1) he⟩

instance : NoZeroDivisors Int2 := by
  refine ⟨?_⟩
  intro x y h
  apply or_iff_not_imp_left.mpr
  intro hx
  obtain ⟨k,hk⟩ := witness hx
  apply torsion k
  intro n
  obtain ⟨r,hr⟩ := cofactor hk n
  rw [← hr,mul_comm (ev n x),mul_assoc,← map_mul,h,map_zero,mul_zero]

instance : IsDomain Int2 := NoZeroDivisors.to_isDomain _

abbrev Field2 := FractionRing Int2

#print axioms cofactor
#print axioms torsion
#print axioms instIsDomainInt2

end Graviterra.Dyadic
end
