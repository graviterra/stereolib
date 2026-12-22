import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Ring

/-!
# Graviterra — scalar fractions acting in a noncommutative ring

A representation of an integral domain in any ring that carries its
nonzero elements to units extends to its field of fractions. Fractions
commute with every operator commuting with the original coefficients.
-/

noncomputable section
namespace Graviterra.ScalarFractions

variable {D A : Type} [CommRing D] [IsDomain D] [Ring A]
variable (f : D →+* A) (unit : ∀ a, a ≠ 0 → IsUnit (f a))

local notation "K" => FractionRing D
local notation "i" => algebraMap D (FractionRing D)

lemma ratio (z : K) : ∃ a b : D, b ≠ 0 ∧ z * i b = i a := by
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (nonZeroDivisors D) z
  exact ⟨a,b,mem_nonZeroDivisors_iff_ne_zero.mp b.property,he⟩

def Represents (z : K) (x : A) : Prop :=
  ∀ a b, b ≠ 0 → z * i b = i a → x * f b = f a

include unit

omit [IsDomain D] in
lemma by_one {z : K} {x : A} (a b : D) (hb : b ≠ 0)
    (hz : z * i b = i a) (hx : x * f b = f a) : Represents f z x := by
  intro c d _ hd
  have he : a * d = c * b := by
    apply IsFractionRing.injective D K
    rw [map_mul,map_mul,← hz,← hd]
    ring
  apply (unit b hb).mul_right_cancel
  rw [mul_assoc,← map_mul,mul_comm, map_mul,← mul_assoc,hx,← map_mul,he,map_mul]

lemma existence (z : K) : ∃ x, Represents f z x := by
  obtain ⟨a,b,hb,hz⟩ := ratio z
  obtain ⟨u,hu⟩ := unit b hb
  refine ⟨f a * ↑u⁻¹,by_one f unit a b hb hz ?_⟩
  rw [← hu,mul_assoc,Units.inv_mul,mul_one]

variable {f}

theorem unique {z : K} {x y : A} (hx : Represents f z x) (hy : Represents f z y) : x = y := by
  obtain ⟨a,b,hb,hz⟩ := ratio z
  exact (unit b hb).mul_right_cancel ((hx _ _ hb hz).trans (hy _ _ hb hz).symm)

theorem commutes {z : K} {x y : A} (hx : Represents f z x) (hy : ∀ a, f a * y = y * f a) :
    x * y = y * x := by
  obtain ⟨a,b,hb,hz⟩ := ratio z
  apply (unit b hb).mul_right_cancel
  rw [mul_assoc,← hy,← mul_assoc,hx _ _ hb hz,hy,mul_assoc,hx _ _ hb hz]

variable (f)

def value (z : K) : A := (existence f unit z).choose

lemma rep (z : K) : Represents f z (value f unit z) := (existence f unit z).choose_spec

lemma val_mul (x y : K) : value f unit (x * y) = value f unit x * value f unit y := by
  obtain ⟨a,b,hb,hx⟩ := ratio x
  obtain ⟨c,d,hd,hy⟩ := ratio y
  have eq : x * y * i (b*d) = i (a*c) := by
    rw [map_mul,map_mul,← hx,← hy]
    ring
  have comm : value f unit y * f b = f b * value f unit y :=
    commutes unit (rep f unit y) (fun e => by rw [← map_mul,mul_comm,map_mul])
  apply unique unit (rep f unit _)
  apply by_one f unit (a*c) (b*d) (mul_ne_zero hb hd) eq
  rw [map_mul,← mul_assoc,mul_assoc _ (value f unit y) (f b),comm,← mul_assoc,
    rep f unit x _ _ hb hx,mul_assoc,rep f unit y _ _ hd hy,map_mul]

lemma val_add (x y : K) : value f unit (x + y) = value f unit x + value f unit y := by
  obtain ⟨a,b,hb,hx⟩ := ratio x
  obtain ⟨c,d,hd,hy⟩ := ratio y
  have eq : (x+y) * i (b*d) = i (a*d+c*b) := by
    rw [map_add,map_mul,map_mul,map_mul,← hx,← hy]
    ring
  apply unique unit (rep f unit _)
  apply by_one f unit (a*d+c*b) (b*d) (mul_ne_zero hb hd) eq
  rw [add_mul,map_add]
  congr 1
  · rw [map_mul,← mul_assoc,rep f unit x _ _ hb hx,map_mul]
  rw [mul_comm b d,map_mul,← mul_assoc,rep f unit y _ _ hd hy,map_mul]

lemma val_base (a : D) : value f unit (i a) = f a := by
  have he := rep f unit (i a) a 1 one_ne_zero (by simp)
  simpa using he

def extend : K →+* A where
  toFun := value f unit
  map_zero' := by simpa using val_base f unit 0
  map_one' := by simpa using val_base f unit 1
  map_mul' := val_mul f unit
  map_add' := val_add f unit

theorem extends_base (a : D) : extend f unit (i a) = f a := val_base f unit a

theorem central (z : K) (y : A) (hy : ∀ a, f a * y = y * f a) :
    extend f unit z * y = y * extend f unit z := commutes unit (rep f unit z) hy

#print axioms extend
#print axioms central
#print axioms extends_base

end Graviterra.ScalarFractions
end
