import TetraStereo.Combinatorics.UniversalModeTriangles
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Pi

/-! # Alternating differences at the first distinguishing support

Count translated binary patterns together with their global complements.
If every proper deletion has the same counts, flipping a single bit
negates the difference. Hence there is at most one free difference,
measured by the all-equal pattern. It vanishes in odd arity.
-/
namespace TetraStereo.Combinatorics.Universal.Mode.Necklace

variable {I J : Type} [AddCommGroup I] [Fintype I] [Fintype J] [DecidableEq J]

def read (s : I → Bool) (r : J → I) (i : I) := fun j => s (i + r j)

def opposite (x : J → Bool) := fun j => !(x j)

def count (s : I → Bool) (r : J → I) (x : J → Bool) : ℕ :=
  ∑ i, if read s r i = x then 1 else 0

/-- Translation count up to simultaneous complement. At empty support
both patterns agree, so each start is counted twice. -/
def bin (s : I → Bool) (r : J → I) (x : J → Bool) := count s r x + count s r (opposite x)

def erase {A : Type} (j : J) (x : J → A) : {k // k ≠ j} → A := fun k => x k.val

def toggle (j : J) (x : J → Bool) : J → Bool := fun k => if k = j then !(x k) else x k

omit [Fintype J] [DecidableEq J] in
theorem opposite_twice (x : J → Bool) : opposite (opposite x) = x := by
  funext j
  simp [opposite]

omit [DecidableEq J] in
theorem bin_opposite (s : I → Bool) (r : J → I) (x : J → Bool) :
    bin s r (opposite x) = bin s r x := by rw [bin,opposite_twice,bin,add_comm]

private theorem split_indicator (j : J) (u x : J → Bool) :
    (if erase j u = erase j x then 1 else 0) =
    (if u = x then 1 else 0) + (if u = toggle j x then 1 else 0) := by
  have same : erase j (toggle j x) = erase j x := by
    funext k
    simp [erase,toggle,k.property]
  have ne : x ≠ toggle j x := by
    intro h
    have e := congrFun h j
    simp [toggle] at e
  by_cases h : erase j u = erase j x
  · have g (k : J) (hk : k ≠ j) : u k = x k := congrFun h ⟨k,hk⟩
    by_cases a : u j = x j
    · have f : u = x := funext fun k => by
        by_cases e : k = j
        · exact e.symm ▸ a
        exact g k e
      simp [f,ne]
    have b : u j = !(x j) := by cases h₁ : u j <;> cases h₂ : x j <;> simp_all
    have f : u = toggle j x := funext fun k => by
      by_cases e : k = j
      · simp [toggle,e,b]
      simp [toggle,e,g k e]
    simp [f,same,ne.symm]
  have a : u ≠ x := fun e => h (congrArg (erase j) e)
  have b : u ≠ toggle j x := fun e => h ((congrArg (erase j) e).trans same)
  simp [h,a,b]

private theorem count_erase (s : I → Bool) (r : J → I) (j : J) (x : J → Bool) :
    count s (erase j r) (erase j x) = count s r x + count s r (toggle j x) := by
  rw [count,count,count,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => split_indicator j (read s r i) x

theorem bin_erase (s : I → Bool) (r : J → I) (j : J) (x : J → Bool) :
    bin s (erase j r) (erase j x) = bin s r x + bin s r (toggle j x) := by
  have e : toggle j (opposite x) = opposite (toggle j x) := by
    funext k
    by_cases h : k = j <;> simp [toggle,opposite,h]
  unfold bin
  change count s (erase j r) (erase j x) + count s (erase j r) (erase j (opposite x)) = _
  rw [count_erase,count_erase,e]
  omega

def AgreeBelow (s t : I → Bool) (r : J → I) : Prop :=
  ∀ (j : J) (u : {k // k ≠ j} → Bool), bin s (erase j r) u = bin t (erase j r) u

def weight (x : J → Bool) := (Finset.univ.filter fun j => x j).card

private theorem alternating (D : (J → Bool) → ℤ)
    (flip : ∀ j x, D (toggle j x) = -D x) (x : J → Bool) :
    D x = (-1 : ℤ) ^ weight x * D (fun _ => false) := by
  let mask (S : Finset J) := fun j => decide (j ∈ S)
  have e (S : Finset J) : D (mask S) = (-1 : ℤ)^S.card * D (fun _ => false) := by
    induction S using Finset.induction with
    | empty => simp [mask]
    | @insert j S h ih =>
      have g : mask (insert j S) = toggle j (mask S) := by
        funext k
        by_cases a : k = j <;> simp [mask,toggle,a,h]
      rw [g,flip,ih,Finset.card_insert_of_notMem h,pow_succ]
      simp
  have eq : mask (Finset.univ.filter fun j => x j) = x := by funext j; simp [mask]
  have g := e (Finset.univ.filter fun j => x j)
  rw [eq] at g
  exact g

def delta (s t : I → Bool) (r : J → I) (x : J → Bool) : ℤ :=
  (bin s r x : ℤ) - bin t r x

variable {s t : I → Bool} {r : J → I}

theorem AgreeBelow.parity (h : AgreeBelow s t r) (x : J → Bool) :
    delta s t r x = (-1 : ℤ) ^ weight x * delta s t r (fun _ => false) := by
  apply alternating
  intro j v
  have e := h j (erase j v)
  rw [bin_erase,bin_erase] at e
  unfold delta
  omega

theorem AgreeBelow.all_iff (h : AgreeBelow s t r) :
    (∀ x, bin s r x = bin t r x) ↔ bin s r (fun _ => false) = bin t r (fun _ => false) := by
  refine ⟨fun e => e _,fun e x => ?_⟩
  have g := h.parity x
  simp only [delta,e,sub_self,mul_zero] at g
  omega

theorem AgreeBelow.odd (h : AgreeBelow s t r) (odd : Odd (Fintype.card J)) :
    ∀ x, bin s r x = bin t r x := by
  apply h.all_iff.mpr
  have g := h.parity (opposite (fun _ => false))
  have w : weight (opposite (fun _ : J => false)) = Fintype.card J := by simp [weight,opposite]
  rw [w,odd.neg_one_pow,neg_one_mul] at g
  simp only [delta,bin_opposite] at g
  omega

assert_kernel_only opposite_twice
assert_kernel_only bin_opposite
assert_kernel_only bin_erase
assert_kernel_only AgreeBelow.parity
assert_kernel_only AgreeBelow.all_iff
assert_kernel_only AgreeBelow.odd
end TetraStereo.Combinatorics.Universal.Mode.Necklace
