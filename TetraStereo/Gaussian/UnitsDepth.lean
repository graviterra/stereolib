import TetraStereo.Gaussian.UnitsPrefix
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-!
# Graviterra — filling the binary multiplicity space

Choose the maximal r with D(r)² ≤ 2ⁿ. Each stage acts on the full 2ⁿ
coordinates, with a zero extension on the Euclidean remainder. Only the
quotient of full multiplicity actions is assumed. The missing projection
factors through the leftover coordinates, whose relative size goes to
zero. Hence these repeated actions are unital in the quotient.
-/

noncomputable section
namespace Graviterra.UnitsDepth

open UnitsPrefix

def width (r : ℕ) := Nat.factorial r ^ (2 ^ r : ℕ)

theorem width_card (r : ℕ) : Fintype.card (BasisIndex r) = width r := by
  simp [BasisIndex, Word, width]

theorem le_width (r : ℕ) : r ≤ width r :=
  (Nat.self_le_factorial r).trans (Nat.le_self_pow (pow_ne_zero r two_ne_zero) _)

def depth (n : ℕ) := Nat.findGreatest (fun r => width r ^ 2 ≤ 2 ^ n) (2 ^ n)

theorem fits (n : ℕ) : width (depth n) ^ 2 ≤ 2 ^ n := by
  have h : width 0 ^ 2 ≤ 2 ^ n := by
    simpa [width] using (show 1 ≤ 2 ^ n from Nat.one_le_pow n 2 (by decide))
  exact Nat.findGreatest_spec (P := fun r => width r ^ 2 ≤ 2 ^ n) (Nat.zero_le _) h

theorem maximal {n r : ℕ} (h : width r ^ 2 ≤ 2 ^ n) : r ≤ depth n :=
  Nat.le_findGreatest (P := fun i => width i ^ 2 ≤ 2 ^ n)
    ((le_width r).trans ((Nat.le_self_pow two_ne_zero _).trans h)) h

theorem grows (r : ℕ) : ∃ N, ∀ n ≥ N, r ≤ depth n :=
  ⟨width r ^ 2, fun n h => maximal (h.trans n.lt_two_pow_self.le)⟩

def copies (n : ℕ) := 2 ^ n / width (depth n)
def leftover (n : ℕ) := 2 ^ n % width (depth n)

abbrev Slots (n : ℕ) :=
  (Fin (copies n) × BasisIndex (depth n)) ⊕ Fin (leftover n)

theorem slots_card (n : ℕ) : Fintype.card (Slots n) = 2 ^ n := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, width_card,
    Nat.mul_comm]
  exact Nat.div_add_mod _ _

theorem small (k : ℕ) : ∃ N, ∀ n ≥ N, k * leftover n ≤ 2 ^ n := by
  obtain ⟨N, hN⟩ := grows k
  refine ⟨N, fun n hn => ?_⟩
  have h : leftover n < width (depth n) :=
    Nat.mod_lt _ (pow_pos (Nat.factorial_pos _) _)
  exact (Nat.mul_le_mul ((hN n hn).trans (le_width _)) h.le).trans
    (by rw [← pow_two]; exact fits n)

variable (R : Type*) [CommRing R]

abbrev Full (n : ℕ) := Module.End R (Slots n → R)
abbrev Sequence := ∀ n : ℕ, Full R n

variable {R} {n : ℕ}

/-- Diagonal repetition on each complete tensor block. -/
def repeatBlocks (T : Stage R (depth n)) : Full R n where
  toFun x
    | .inl (i,v) => T (fun w => x (.inl (i,w))) v
    | .inr _ => 0
  map_add' x y := by
    funext s
    rcases s with ⟨i,v⟩ | a
    · exact congrFun (map_add T (fun w => x (.inl (i,w))) (fun w => y (.inl (i,w)))) v
    · exact (zero_add (0 : R)).symm
  map_smul' c x := by
    funext s
    rcases s with ⟨i,v⟩ | a
    · exact congrFun (map_smul T c (fun w => x (.inl (i,w)))) v
    · exact (smul_zero (A := R) c).symm

def repeatAll (x : ∀ n, Stage R (depth n)) : Sequence R :=
  fun n => repeatBlocks (n := n) (x n)

theorem repeat_add (x y : ∀ n, Stage R (depth n)) :
    repeatAll (x + y) = repeatAll x + repeatAll y := by
  funext n
  apply LinearMap.ext
  intro v
  funext s
  rcases s with ⟨i,w⟩ | a
  · rfl
  · exact (zero_add (0 : R)).symm

theorem repeat_mul (x y : ∀ n, Stage R (depth n)) :
    repeatAll (x * y) = repeatAll x * repeatAll y := by
  funext n
  apply LinearMap.ext
  intro v
  funext s
  rcases s with ⟨i,w⟩ | a <;> rfl

def restrictRest : (Slots n → R) →ₗ[R] (Fin (leftover n) → R) where
  toFun x i := x (.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def extendRest : (Fin (leftover n) → R) →ₗ[R] (Slots n → R) where
  toFun x
    | .inl _ => 0
    | .inr i => x i
  map_add' _ _ := by
    funext s
    cases s
    · exact (zero_add (0 : R)).symm
    · rfl
  map_smul' c _ := by
    funext s
    cases s
    · exact (smul_zero (A := R) c).symm
    · rfl

/-- The identity deficit factors through a free module of relative size
tending to zero. This formulation also applies to integral coefficients. -/
def Negligible (x : Sequence R) :=
  ∀ k : ℕ, ∃ N, ∀ n ≥ N, ∃ m : ℕ, k * m ≤ 2 ^ n ∧
    ∃ a : (Slots n → R) →ₗ[R] (Fin m → R),
    ∃ b : (Fin m → R) →ₗ[R] (Slots n → R), x n = b.comp a

theorem deficit : Negligible ((1 : Sequence R) - repeatAll 1) := by
  intro k
  obtain ⟨N, hN⟩ := small k
  refine ⟨N, fun n hn => ⟨leftover n, hN n hn, restrictRest, extendRest, ?_⟩⟩
  apply LinearMap.ext
  intro v
  funext s
  rcases s with ⟨i,w⟩ | a
  · exact sub_self (v (.inl (i,w)))
  · exact sub_zero (v (.inr a))

theorem eventually_zero {x : Sequence R} (h : ∃ N, ∀ n ≥ N, x n = 0) :
    Negligible x := by
  obtain ⟨N, hN⟩ := h
  exact fun k => ⟨N, fun n hn => ⟨0, by simp, 0, 0, by simp [hN n hn]⟩⟩

variable {A K : Type*} [Ring A] [Field K] {P : Subring A} {f : K →+* A}

/-- The full multiplicity algebra acts by arithmetic graphs. Its kernel
contains the operators of negligible factorization size. -/
structure QuotientAction (R : Type*) [CommRing R] (f : K →+* A) (P : Subring A) where
  q : Sequence R →+* A
  kills : ∀ x, Negligible x → q x = 0
  base : ∀ c, f c ∈ P
  inside : ∀ x, q x ∈ P
  central : ∀ x c, q x * f c = f c * q x

variable (Q : QuotientAction R f P)

def realize : Realization R f P where
  depth := depth
  grows := grows
  act :=
    { toFun := fun x => Q.q (repeatAll x)
      map_zero' := by
        apply Q.kills
        apply eventually_zero
        refine ⟨0, fun n _ => ?_⟩
        apply LinearMap.ext
        intro v
        funext s
        cases s <;> rfl
      map_one' := by
        have h := Q.kills _ (deficit (R := R))
        rw [map_sub, map_one, sub_eq_zero] at h
        exact h.symm
      map_add' := fun x y => by rw [repeat_add, map_add]
      map_mul' := fun x y => by rw [repeat_mul, map_mul] }
  tail x y h := by
    change Q.q (repeatAll x) = Q.q (repeatAll y)
    rw [← sub_eq_zero, ← map_sub]
    apply Q.kills
    apply eventually_zero
    obtain ⟨N, hN⟩ := h
    exact ⟨N, fun n hn => by simp [repeatAll, hN n hn]⟩
  base := Q.base
  inside _ := Q.inside _
  central _ _ := Q.central _ _

include Q in
theorem lift {L : Type*} [Field L] [Algebra K L] [Nontrivial A]
    (code : L ↪ (ℕ → Bool)) (alg : ∀ x : L, IsIntegral K x) :
    ∃ g : L →+* A, Function.Injective g ∧
      (∀ k, g (algebraMap K L k) = f k) ∧ (∀ x, g x ∈ P) :=
  UnitsPrefix.lift (realize Q) code alg

#print axioms width_card
#print axioms fits
#print axioms maximal
#print axioms grows
#print axioms slots_card
#print axioms small
#print axioms deficit
#print axioms realize
#print axioms lift

end Graviterra.UnitsDepth
end
