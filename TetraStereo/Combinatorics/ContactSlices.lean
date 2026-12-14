import TetraStereo.Combinatorics.ContactWalsh
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-! # Cube slices cut out by affine forms

An exchange argument proves injectivity of the weighted up operator below
the middle layer. Applied to the highest Walsh coefficients of a product
of affine forms this bounds the support of any participating slice.
-/

namespace TetraStereo.Combinatorics.ContactSlices

open Finset
open TetraStereo.Combinatorics.ContactWalsh (Cube phase char coeff coeff_apply inversion coeff_char)
open scoped Classical
noncomputable section

variable {I : Type*} {a : I → ℝ} {A S : Finset I} {c : Finset I → ℝ} {r : ℕ}

def up (a : I → ℝ) (c : Finset I → ℝ) (T : Finset I) :=
  ∑ i ∈ T, a i * c (T.erase i)

private theorem extend {i : I} (hi : i ∉ S) :
    up a c (insert i S) = a i * c S + up a (fun t => c (insert i t)) S := by
  unfold up
  rw [sum_insert hi, erase_insert hi]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [erase_insert_of_ne (show i ≠ j from fun e => hi (e.symm ▸ hj))]

private theorem exchange {i j : I} (hi : i ∉ S) (hj : j ∉ S)
    (ei : up a c (insert i S) = 0) (ej : up a c (insert j S) = 0) :
    up a (fun t => a j * c (insert i t) - a i * c (insert j t)) S = 0 := by
  rw [extend hi] at ei
  rw [extend hj] at ej
  have eq : up a (fun t => a j * c (insert i t) - a i * c (insert j t)) S =
      a j * up a (fun t => c (insert i t)) S - a i * up a (fun t => c (insert j t)) S := by
    unfold up
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k _
    ring
  rw [eq, eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ei),
    eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans ej)]
  ring

/-- Erasing two coordinates lowers the degree of their weighted difference
by one. By induction that difference vanishes, making every summand equal. -/
theorem up_injective (wide : 2 * r < (A.filter fun i => a i ≠ 0).card)
    (kill : ∀ T ⊆ A, T.card = r + 1 → up a c T = 0)
    (sub : S ⊆ A) (size : S.card = r) : c S = 0 := by
  induction r generalizing A c S with
  | zero =>
    rw [Nat.mul_zero] at wide
    obtain ⟨j, hj'⟩ := card_pos.mp wide
    obtain ⟨hj, active⟩ := mem_filter.mp hj'
    have h := kill {j} (singleton_subset_iff.mpr hj) (by simp)
    rw [card_eq_zero.mp size]
    simpa [up, active] using h
  | succ r ih =>
    obtain ⟨j, hj', out⟩ := exists_mem_notMem_of_card_lt_card
      (show S.card < (A.filter fun i => a i ≠ 0).card by omega)
    obtain ⟨hj, active⟩ := mem_filter.mp hj'
    have same (i : I) (hi : i ∈ insert j S) :
        a i * c ((insert j S).erase i) = a j * c S := by
      rcases mem_insert.mp hi with rfl | hi
      · rw [erase_insert out]
      have ne : i ≠ j := fun e => out (e ▸ hi)
      have hiA := sub hi
      have hjA := mem_erase.mpr ⟨ne.symm, hj'⟩
      have eq := ih (A := (A.erase i).erase j)
        (c := fun t => a j * c (insert i t) - a i * c (insert j t))
        (S := S.erase i)
        (by
          rw [filter_erase, filter_erase, card_erase_of_mem hjA]
          by_cases h : i ∈ A.filter fun k => a k ≠ 0
          · rw [card_erase_of_mem h]; omega
          · rw [erase_eq_of_notMem h]; omega)
        (by
          intro T hT sz
          obtain ⟨hT', hj'⟩ := subset_erase.mp hT
          obtain ⟨hT'', hi'⟩ := subset_erase.mp hT'
          exact exchange hi' hj'
            (kill _ (insert_subset hiA hT'') (by rw [card_insert_of_notMem hi', sz]))
            (kill _ (insert_subset hj hT'') (by rw [card_insert_of_notMem hj', sz])))
        (subset_erase.mpr ⟨erase_subset_erase _ sub, fun h => out (mem_of_mem_erase h)⟩)
        (by rw [card_erase_of_mem hi, size]; omega)
      simp only [insert_erase hi] at eq
      rw [erase_insert_of_ne ne.symm]
      exact (sub_eq_zero.mp eq).symm
    have h := kill (insert j S) (insert_subset hj sub) (by rw [card_insert_of_notMem out, size])
    unfold up at h
    rw [sum_congr rfl same, sum_const, nsmul_eq_mul, card_insert_of_notMem out] at h
    have nonzero : ((S.card + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nonzero)).resolve_left (active)

variable [Fintype I]

def freq (S : Finset I) : Cube I := fun i => if i ∈ S then 1 else 0

def fourier (f : Cube I → ℝ) (S : Finset I) := coeff (freq S) f

def affine (a : I → ℝ) (b : ℝ) (x : Cube I) := b + ∑ i, a i * phase (x i)

private def toggle (S : Finset I) (i : I) := if i ∈ S then S.erase i else insert i S

private theorem shift (i : I) (x : Cube I) :
    char (freq S) x * phase (x i) = char (freq (toggle S i)) x := by
  have e : char (freq {i}) x = phase (x i) := by simp [char, freq, ite_mul]
  rw [← e, ContactWalsh.char_mul]
  congr 1
  funext j
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases h : j = i
  · subst j
    by_cases hi : i ∈ S <;> simp [toggle, hi, freq, two]
  · by_cases hi : i ∈ S <;> simp [toggle, hi, freq, h]

private theorem affine_mul (a : I → ℝ) (b : ℝ) (f : Cube I → ℝ) (S : Finset I) :
    fourier (affine a b * f) S =
      b * fourier f S + ∑ i, a i * fourier f (toggle S i) := by
  have e : affine a b * f = b • f + ∑ i, a i • (fun x => phase (x i) * f x) := by
    funext x
    simp [affine, Finset.sum_apply, add_mul, sum_mul, mul_assoc]
  rw [e]
  simp only [fourier, map_add, map_sum, map_smul, smul_eq_mul]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [coeff_apply, ← mul_assoc, shift]

variable {J : Type*}

/-- A product of k affine forms has no Walsh coefficients above level k. -/
theorem degree (w : J → I → ℝ) (b : J → ℝ) (F : Finset J) :
    ∀ S : Finset I, F.card < S.card →
      fourier (∏ j ∈ F, affine (w j) (b j)) S = 0 := by
  induction F using Finset.induction_on with
  | empty =>
    intro S hs
    obtain ⟨i, hi⟩ := card_pos.mp (show 0 < S.card by simpa using hs)
    have nz : freq S ≠ 0 := by
      intro eq
      have h := congrFun eq i
      simp [freq, hi] at h
    have e : (1 : Cube I → ℝ) = char 0 := by funext x; simp [char, phase]
    rw [prod_empty, fourier, e, coeff_char, if_neg nz]
  | @insert j F hj ih =>
    intro S hs
    rw [card_insert_of_notMem hj] at hs
    rw [prod_insert hj, affine_mul, ih S (by omega), mul_zero, zero_add]
    apply sum_eq_zero
    intro i _
    rw [ih, mul_zero]
    unfold toggle
    split
    · rename_i hi
      rw [card_erase_of_mem hi]
      omega
    · rename_i hi
      rw [card_insert_of_notMem hi]
      omega

private theorem maximal {f : Cube I → ℝ} {x : Cube I} (nz : f x ≠ 0) :
    ∃ S : Finset I, fourier f S ≠ 0 ∧ ∀ T : Finset I, S.card < T.card → fourier f T = 0 := by
  let W := univ.filter fun S : Finset I => fourier f S ≠ 0
  have ne : W.Nonempty := by
    by_contra h
    have zero (u : Cube I) : coeff u f = 0 := by
      let S := univ.filter fun i => u i ≠ 0
      have eq : freq S = u := by
        funext i
        rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (u i) with hi | hi <;>
          simp [freq, S, hi]
      rw [← eq]
      exact Classical.byContradiction fun hc => h ⟨S, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
    have he := congrFun (inversion f) x
    simp [zero] at he
    exact nz he.symm
  obtain ⟨S, hs, max⟩ := exists_max_image W Finset.card ne
  refine ⟨S, (mem_filter.mp hs).2, fun T ht => ?_⟩
  exact Classical.byContradiction fun hn => ht.not_ge (max T (mem_filter.mpr ⟨mem_univ _, hn⟩))
/-- A nonzero function of degree at most d supported on an affine slice
forces that form to use at most 2d coordinates, even with inactive variables. -/
theorem support_bound {f : Cube I → ℝ} {x : Cube I} {b : ℝ} {d : ℕ}
    (nz : f x ≠ 0) (vanish : affine a b * f = 0)
    (deg : ∀ S : Finset I, d < S.card → fourier f S = 0) :
    (univ.filter fun i => a i ≠ 0).card ≤ 2 * d := by
  obtain ⟨S, hs, top⟩ := maximal nz
  have le : S.card ≤ d := le_of_not_gt fun h => hs (deg S h)
  by_contra! wide
  apply hs
  refine up_injective (a := a) (A := univ) (r := S.card) (by omega) ?_ (subset_univ _) rfl
  intro T _ sz
  have eq := affine_mul a b f T
  rw [vanish, top T (by omega), mul_zero, zero_add] at eq
  have zero : fourier (0 : Cube I → ℝ) T = 0 := by simp [fourier]
  rw [zero] at eq
  rw [← eq.symm]
  unfold up
  calc
    _ = ∑ i ∈ T, a i * fourier f (toggle T i) := by
      apply sum_congr rfl
      intro i hi
      simp [toggle, hi]
    _ = _ := sum_subset (subset_univ T) (by
      intro i _ hi
      rw [toggle, if_neg hi, top _ (by rw [card_insert_of_notMem hi]; omega), mul_zero])

/-- At a private point of a covering slice, all the other factors are
nonzero. Their product witnesses the support bound. -/
theorem private_point [Fintype J] (w : J → I → ℝ) (b : J → ℝ) (j : J)
    (cover : ∀ x, ∃ k, affine (w k) (b k) x = 0)
    (x : Cube I) (privateAt : ∀ k, affine (w k) (b k) x = 0 → k = j) :
    (univ.filter fun i => w j i ≠ 0).card ≤ 2 * (Fintype.card J - 1) := by
  let F := univ.erase j
  let f := ∏ k ∈ F, affine (w k) (b k)
  have h : f x ≠ 0 := by
    unfold f
    rw [Finset.prod_apply]
    exact prod_ne_zero_iff.mpr fun k hk eq => (mem_erase.mp hk).1 (privateAt k eq)
  have h0 : affine (w j) (b j) * f = 0 := by
    funext y
    obtain ⟨k, hk⟩ := cover y
    simp only [Pi.mul_apply, Pi.zero_apply, f, Finset.prod_apply]
    by_cases e : k = j
    · subst k; rw [hk, zero_mul]
    · rw [prod_eq_zero (mem_erase.mpr ⟨e, mem_univ k⟩) hk, mul_zero]
  have sz : F.card = Fintype.card J - 1 := card_erase_of_mem (mem_univ j)
  rw [← sz]
  exact support_bound h h0 (degree w b F)

theorem partition_bound [Fintype J] (w : J → I → ℝ) (b : J → ℝ) (j : J)
    (partition : ∀ x, ∃! k, affine (w k) (b k) x = 0)
    (hit : ∃ x, affine (w j) (b j) x = 0) :
    (univ.filter fun i => w j i ≠ 0).card ≤ 2 * (Fintype.card J - 1) := by
  obtain ⟨x, hx⟩ := hit
  exact private_point w b j (fun y => (partition y).exists) x
    fun _ hk => (partition x).unique hk hx

end
end TetraStereo.Combinatorics.ContactSlices

assert_kernel_only TetraStereo.Combinatorics.ContactSlices.up_injective
assert_kernel_only TetraStereo.Combinatorics.ContactSlices.degree
assert_kernel_only TetraStereo.Combinatorics.ContactSlices.support_bound
assert_kernel_only TetraStereo.Combinatorics.ContactSlices.private_point
assert_kernel_only TetraStereo.Combinatorics.ContactSlices.partition_bound
