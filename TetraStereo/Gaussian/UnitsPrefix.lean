import TetraStereo.Gaussian.ScalarAlgebraic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Graviterra — simultaneous matrix units from binary prefixes

At depth r we use the tensor basis with one digit in Fin (r!) per word of
length r. An entry of the d by d system replaces the first coordinate in
the chosen digit's decomposition into d times r!/d. The stage action is
concrete. The passage to the arithmetic table needs a unital action of the
product of the multiplicity algebras identifying eventually equal families.
In the paper the small leftover summand disappears in this action.
-/

noncomputable section
namespace Graviterra.UnitsPrefix

open Function ScalarMatrices ScalarAlgebraic

abbrev Word (r : ℕ) := Fin r → Bool
abbrev BasisIndex (r : ℕ) := Word r → Fin (Nat.factorial r)
abbrev Stage (R : Type*) [CommRing R] (r : ℕ) := Module.End R (BasisIndex r → R)

variable {r d m : ℕ}

def splitDigit (hd : 0 < d) (h : d ≤ r) :
    Fin (Nat.factorial r) ≃ Fin d × Fin (Nat.factorial r / d) :=
  (finCongr (Nat.mul_div_cancel' (Nat.dvd_factorial hd h)).symm).trans finProdFinEquiv.symm

variable (R : Type*) [CommRing R]

/-- A repeated matrix entry in one tensor factor, written on functions on
the tensor basis. The other digits and the repetition index are unchanged. -/
def entry (a : Word r) (hd : 0 < d) (h : d ≤ r) (i j : Fin d) : Stage R r where
  toFun x v := if (splitDigit hd h (v a)).1 = i then
    x (update v a ((splitDigit hd h).symm (j, (splitDigit hd h (v a)).2))) else 0
  map_add' x y := by
    funext v
    simp only [Pi.add_apply]
    split <;> simp
  map_smul' c x := by
    funext v
    simp only [Pi.smul_apply, RingHom.id_apply]
    split <;> simp

theorem entry_apply (a : Word r) (hd : 0 < d) (h : d ≤ r) (i j : Fin d)
    (x : BasisIndex r → R) (v : BasisIndex r) :
    entry R a hd h i j x v = if (splitDigit hd h (v a)).1 = i then
      x (update v a ((splitDigit hd h).symm (j, (splitDigit hd h (v a)).2))) else 0 :=
  rfl

theorem entry_prod (a : Word r) (hd : 0 < d) (h : d ≤ r) (i j k l : Fin d) :
    entry R a hd h i j * entry R a hd h k l =
      if j = k then entry R a hd h i l else 0 := by
  apply LinearMap.ext
  intro x
  funext v
  by_cases hj : j = k <;>
    simp [Module.End.mul_apply, entry_apply, hj]

theorem entry_unit (a : Word r) (hd : 0 < d) (h : d ≤ r) :
    ∑ i, entry R a hd h i i = 1 := by
  apply LinearMap.ext
  intro x
  funext v
  simp [LinearMap.sum_apply, Finset.sum_apply, entry_apply]

theorem entry_commute (a b : Word r) (hab : a ≠ b)
    (hd : 0 < d) (h : d ≤ r) (i j : Fin d)
    (hm : 0 < m) (k : m ≤ r) (u v : Fin m) :
    entry R a hd h i j * entry R b hm k u v =
      entry R b hm k u v * entry R a hd h i j := by
  apply LinearMap.ext
  intro x
  funext w
  simp only [Module.End.mul_apply, entry_apply, update_of_ne hab,
    update_of_ne hab.symm, update_comm hab]
  split_ifs <;> rfl

def initial (s : ℕ → Bool) (r : ℕ) : Word r := fun i => s i.val

theorem separate {s t : ℕ → Bool} (hne : s ≠ t) :
    ∃ k, ∀ r ≥ k, initial s r ≠ initial t r := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  exact ⟨i + 1, fun r hr e => hi (congrFun e ⟨i, hr⟩)⟩

variable {R} {K A L : Type*} [Field K] [Ring A] {f : K →+* A} {P : Subring A}

/-- A finite-stage realization after discarding the negligible remainder.
No matrix systems or pairwise commutation among slots are assumed. -/
structure Realization (R : Type*) [CommRing R] (f : K →+* A) (P : Subring A) where
  depth : ℕ → ℕ
  grows : ∀ k, ∃ N, ∀ n ≥ N, k ≤ depth n
  act : (∀ n, Stage R (depth n)) →+* A
  tail : ∀ x y, (∃ N, ∀ n ≥ N, x n = y n) → act x = act y
  base : ∀ x, f x ∈ P
  inside : ∀ x, act x ∈ P
  central : ∀ x c, act x * f c = f c * act x

variable (S : Realization R f P)

def family (s : ℕ → Bool) (hd : 0 < d) (i j : Fin d) (n : ℕ) : Stage R (S.depth n) :=
  if h : d ≤ S.depth n then entry R (initial s _) hd h i j else 0

def system (s : ℕ → Bool) (d : ℕ) (hd : 0 < d) : System f (Fin d) where
  e i j := S.act (family S s hd i j)
  prod i j k l := by
    rw [← map_mul]
    by_cases hj : j = k
    · rw [if_pos hj]
      apply S.tail
      obtain ⟨N, hN⟩ := S.grows d
      exact ⟨N, fun n hn => by simp [family, hN n hn, entry_prod, hj]⟩
    · rw [if_neg hj, ← map_zero S.act]
      apply S.tail
      obtain ⟨N, hN⟩ := S.grows d
      exact ⟨N, fun n hn => by simp [family, hN n hn, entry_prod, hj]⟩
  unit := by
    rw [← map_sum, ← map_one S.act]
    apply S.tail
    obtain ⟨N, hN⟩ := S.grows d
    exact ⟨N, fun n hn => by simp [Finset.sum_apply, family, hN n hn, entry_unit]⟩
  central x i j := S.central _ x

/-- Different sizes at the same word need no compatibility. A single
sequence of depths works simultaneously for every pair of distinct strings. -/
def supply (code : L ↪ (ℕ → Bool)) : Supply f P L where
  base := S.base
  matrices x := system S (code x)
  inside _ _ _ _ _ := S.inside _
  commute x y hxy d hd i j m hm u v := by
    obtain ⟨k, hk⟩ := separate (code.injective.ne hxy)
    obtain ⟨N, hN⟩ := S.grows (max k (max d m))
    simp only [system, ← map_mul]
    apply S.tail
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hN n hn)
    obtain ⟨h₃, h₄⟩ := max_le_iff.mp h₂
    simp only [Pi.mul_apply, family, dif_pos h₃, dif_pos h₄]
    exact entry_commute R _ _ (hk _ h₁) hd h₃ i j hm h₄ u v

include S in
/-- Lift the whole represented base field through any algebraic extension
admitting a binary code, retaining the specified subring constraint. -/
theorem lift [Field L] [Algebra K L] [Nontrivial A] (code : L ↪ (ℕ → Bool))
    (alg : ∀ x : L, IsIntegral K x) :
    ∃ g : L →+* A, Function.Injective g ∧
      (∀ k, g (algebraMap K L k) = f k) ∧ (∀ x, g x ∈ P) :=
  ScalarAlgebraic.lift (supply S code) alg

#print axioms entry_prod
#print axioms entry_unit
#print axioms entry_commute
#print axioms separate
#print axioms supply
#print axioms lift

end Graviterra.UnitsPrefix
end
