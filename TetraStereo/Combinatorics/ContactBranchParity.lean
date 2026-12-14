import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators
import TetraStereo.KernelOnly

/-! # A common first arm obstructs an odd equation at three sites

A reading bit records disagreement of the two signs. A second bit chooses
the sign of the first arm. The coefficients may already incorporate fixed
switches. Only congruences modulo eight are needed, with no uniqueness or
closure hypothesis on the lifts.
-/

namespace TetraStereo.Combinatorics.ContactBranchParity

open Finset

variable {I : Type*} [Fintype I]

def bit (r : Bool) : ℤ := if r then 1 else 0

def signed (r : Bool) (b : ℤ) : ℤ := if r then -b else b

def term (a b : ℤ) (r x : Bool) : ℤ := signed x (a + signed r b)

def weight (r : I → Bool) : ℤ := ∑ i, bit (r i)

def score (a b : I → ℤ) (r x : I → Bool) : ℤ :=
  ∑ i, term (a i) (b i) (r i) (x i)

/-- The reading for which the pair contributes zero modulo four. -/
def preferred (a b : ℤ) : Bool := decide ((a + b) % 4 ≠ 0)

theorem preferred_zero {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    (a + signed (preferred a b) b) % 4 = 0 := by
  simp only [signed, preferred, decide_eq_true_eq]
  split <;> omega

theorem pair_residue {a b : ℤ} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (r x : Bool) :
    4 ∣ term a b r x - 2 * (bit r - bit (preferred a b)) := by
  have h := preferred_zero ha hb
  cases e : preferred a b <;> rw [e] at h <;>
    cases r <;> cases x <;> simp [term, signed, bit] at h ⊢ <;> omega

variable {a b : I → ℤ} {r x : I → Bool}

/-- Any one lift of score zero modulo eight fixes the parity of the
preferred word. -/
theorem preferred_parity (ha : ∀ i, a i % 2 = 1) (hb : ∀ i, b i % 2 = 1)
    (h : score a b r x % 8 = 0) :
    weight (fun i => preferred (a i) (b i)) % 2 = weight r % 2 := by
  have d : 4 ∣ score a b r x - 2 * (weight r - weight (fun i => preferred (a i) (b i))) := by
    unfold score weight
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    exact dvd_sum fun i _ => pair_residue (ha i) (hb i) (r i) (x i)
  omega

/-- Reverse the whole lift if necessary. -/
theorem orient {i j k : I} (hij : x i = x j) (hik : x i = x k)
    (h : score a b r x % 8 = 0) :
    ∃ y, y i = false ∧ y j = false ∧ y k = false ∧ score a b r y % 8 = 0 := by
  cases hx : x i
  · exact ⟨x, hx, hij.symm.trans hx, hik.symm.trans hx, h⟩
  have eq : score a b r (fun t => !(x t)) = -score a b r x := by
    unfold score
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro t _
    cases ht : x t <;> simp [term, signed, ht]
  refine ⟨fun t => !(x t), ?_, ?_, ?_, ?_⟩
  · simp [hx]
  · simp [← hij, hx]
  · simp [← hik, hx]
  · rw [eq]
    omega

variable [DecidableEq I]

def toggle (r : I → Bool) (i j : I) (t : I) : Bool :=
  if t = i ∨ t = j then !(r t) else r t

theorem toggle_parity (r : I → Bool) {i j : I} (ne : i ≠ j) :
    weight (toggle r i j) % 2 = weight r % 2 := by
  have e : weight (toggle r i j) - weight r =
      (1 - 2 * bit (r i)) + (1 - 2 * bit (r j)) := by
    unfold weight
    rw [← sum_sub_distrib]
    calc
      _ = ∑ t : I, ((if t = i then 1 - 2 * bit (r i) else 0) +
          (if t = j then 1 - 2 * bit (r j) else 0)) := by
        apply sum_congr rfl
        intro t _
        by_cases hi : t = i
        · subst t
          cases hr : r i <;> simp [toggle, bit, hr, ne]
        by_cases hj : t = j
        · subst t
          cases hr : r j <;> simp [toggle, bit, hr, ne.symm]
        simp [toggle, hi, hj]
      _ = _ := by simp [sum_add_distrib]
  omega

/-- At an unchanged preferred site, even reversing both arms has no
effect modulo eight. -/
theorem unchanged {a b : ℤ} {r : Bool} (hz : (a + signed r b) % 4 = 0)
    (x y : Bool) : 8 ∣ term a b r y - term a b r x := by
  cases x <;> cases y <;> simp only [term, signed, Bool.false_eq_true, ↓reduceIte] at * <;>
    omega

/-- Two pinned sites with a simultaneous toggle force their signed
second coefficients to be opposite modulo four. -/
theorem opposite {i j : I} {y : I → Bool} (ne : i ≠ j)
    (hz : ∀ t, (a t + signed (r t) (b t)) % 4 = 0)
    (hx : score a b r x % 8 = 0) (hy : score a b (toggle r i j) y % 8 = 0)
    (xi : x i = false) (xj : x j = false) (yi : y i = false) (yj : y j = false) :
    (signed (r i) (b i) + signed (r j) (b j)) % 4 = 0 := by
  have d : 8 ∣ ∑ t : I, (term (a t) (b t) (toggle r i j t) (y t) -
      term (a t) (b t) (r t) (x t) +
      ((if t = i then 2 * signed (r i) (b i) else 0) +
       (if t = j then 2 * signed (r j) (b j) else 0))) := by
    apply dvd_sum
    intro t _
    by_cases hi : t = i
    · subst t
      cases hr : r i <;> simp [toggle, term, signed, xi, yi, ne, hr] <;> omega
    by_cases hj : t = j
    · subst t
      cases hr : r j <;> simp [toggle, term, signed, xj, yj, ne.symm, hr] <;> omega
    simpa [toggle, hi, hj] using unchanged (hz t) (x t) (y t)
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte] at d
  unfold score at hx hy
  omega

/-- No parity class of readings admits such lifts, even allowing a
different signing at every word and only asking for zero modulo eight. -/
theorem branch_impossible {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ha : ∀ t, a t % 2 = 1) (hb : ∀ t, b t % 2 = 1) (base : I → Bool)
    (cover : ∀ r : I → Bool, weight r % 2 = weight base % 2 →
      ∃ x : I → Bool, x i = x j ∧ x i = x k ∧ score a b r x % 8 = 0) :
    False := by
  obtain ⟨_, _, _, hs⟩ := cover base rfl
  let w := fun t => preferred (a t) (b t)
  have hw : weight w % 2 = weight base % 2 := preferred_parity ha hb hs
  have hz : ∀ t, (a t + signed (w t) (b t)) % 4 = 0 :=
    fun t => preferred_zero (ha t) (hb t)
  have pin : ∀ r : I → Bool, weight r % 2 = weight w % 2 →
      ∃ x : I → Bool, x i = false ∧ x j = false ∧ x k = false ∧ score a b r x % 8 = 0 := by
    intro r hr
    obtain ⟨x, e, f, h⟩ := cover r (hr.trans hw)
    exact orient e f h
  obtain ⟨x, xi, xj, xk, hx⟩ := pin w rfl
  obtain ⟨y, yi, yj, _, hy⟩ := pin (toggle w i j) (toggle_parity w ij)
  obtain ⟨z, zi, _, zk, hz'⟩ := pin (toggle w i k) (toggle_parity w ik)
  obtain ⟨v, _, vj, vk, hv⟩ := pin (toggle w j k) (toggle_parity w jk)
  have d := opposite ij hz hx hy xi xj yi yj
  have e := opposite ik hz hx hz' xi xk zi zk
  have f := opposite jk hz hx hv xj xk vj vk
  have odd : signed (w i) (b i) % 2 = 1 := by
    have := hb i
    cases w i <;> simp [signed] <;> omega
  omega

omit [DecidableEq I] in
/-- Reversing both arms of a site and both coefficients preserves the
reading and the exact score. -/
theorem switch_score (a b : I → ℤ) (r x s : I → Bool) :
    score (fun t => signed (s t) (a t)) (fun t => signed (s t) (b t))
      r (fun t => x t ^^ s t) = score a b r x := by
  unfold score
  apply sum_congr rfl
  intro t _
  cases hs : s t <;> cases r t <;> cases hx : x t <;> simp [term, signed, hs, hx] <;> omega

/-- In a table covering all even readings with a fixed three-site
agreement up to switches, no all-odd equation vanishes on the table. -/
theorem no_odd_equation {i j k : I} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (table : (I → Bool) → (I → Bool) → Prop) (s : I → Bool)
    (cover : ∀ r, weight r % 2 = 0 → ∃ x, table r x)
    (agree : ∀ r x, table r x →
      (x i ^^ s i) = (x j ^^ s j) ∧ (x i ^^ s i) = (x k ^^ s k))
    (ha : ∀ t, a t % 2 = 1) (hb : ∀ t, b t % 2 = 1) :
    ¬ (∀ r x, table r x → score a b r x = 0) := by
  intro vanish
  have odd : ∀ c : I → ℤ, (∀ t, c t % 2 = 1) → ∀ t, signed (s t) (c t) % 2 = 1 := by
    intro c hc t
    have := hc t
    cases s t <;> simp [signed] <;> omega
  apply branch_impossible ij ik jk (odd a ha) (odd b hb) (fun _ => false)
  intro r hr
  obtain ⟨x, hx⟩ := cover r (by simpa [weight, bit] using hr)
  obtain ⟨e, f⟩ := agree r x hx
  refine ⟨fun t => x t ^^ s t, e, f, ?_⟩
  rw [switch_score, vanish r x hx]
  decide

end TetraStereo.Combinatorics.ContactBranchParity
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.preferred_zero
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.pair_residue
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.preferred_parity
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.orient
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.toggle_parity
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.unchanged
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.opposite
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.branch_impossible
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.switch_score
assert_kernel_only TetraStereo.Combinatorics.ContactBranchParity.no_odd_equation
