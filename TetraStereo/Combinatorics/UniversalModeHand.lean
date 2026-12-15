import TetraStereo.Combinatorics.HexagonStrip

/-! # A permutation-invariant signed four-site statistic

The outer sum counts both orientations of every middle edge. For a
symmetric distance weight this is twice the unordered pair sum used in
the arithmetic audit. Any improper symmetry forces zero. The converse
requires a separate check for the family under study.
-/
namespace TetraStereo.Combinatorics.Universal.Mode.Hand
open HexagonStrip
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def field (p : I → V) (i : I) := ∑ k, ‖p k-p i‖^4 • (p k-p i)

def term (p : I → V) (i j : I) :=
  ‖p i-p j‖^4 * det (p i-p j) (field p i) (field p j)

def total (p : I → V) := ∑ i, ∑ j, term p i j

def path (p : I → V) (k i j l : I) :=
  ‖p i-p j‖^4 * (‖p k-p i‖^4 * (‖p l-p j‖^4 * det (p i-p j) (p k-p i) (p l-p j)))

theorem reverse (p : I → V) (i j : I) : term p i j = term p j i := by
  unfold term
  rw [norm_sub_rev (p i) (p j)]
  simp only [det,PiLp.sub_apply]
  ring

private theorem left_sum (a c : V) (b : I → V) (w : I → ℝ) :
    det a (∑ i, w i • b i) c = ∑ i, w i * det a (b i) c := by
  let f : V →ₗ[ℝ] ℝ := {
    toFun := fun x => det a x c
    map_add' := fun x y => by simp only [det,PiLp.add_apply]; ring
    map_smul' := fun s x => by simp only [det,PiLp.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  change f (∑ i, w i • b i) = ∑ i, w i * f (b i)
  simp only [map_sum,map_smul,smul_eq_mul]

private theorem right_sum (a b : V) (c : I → V) (w : I → ℝ) :
    det a b (∑ i, w i • c i) = ∑ i, w i * det a b (c i) := by
  have flip (x y : V) : det a x y = -det a y x := by unfold det; ring
  rw [flip,left_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [flip (c i) b, mul_neg,neg_neg]

theorem expand (p : I → V) :
    total p = ∑ i, ∑ j, ∑ k, ∑ l, path p k i j l := by
  unfold total term field path
  simp only [left_sum]
  simp only [right_sum,Finset.mul_sum]

omit [Fintype I] in
theorem path_transform (p : I → V) (T : V → V) {s : ℝ}
    (length : ∀ x y, ‖T x-T y‖ = ‖x-y‖)
    (volume : ∀ x y z w, det (T x-T y) (T z-T x) (T w-T y) =
      s * det (x-y) (z-x) (w-y)) (k i j l : I) :
    path (T ∘ p) k i j l = s * path p k i j l := by
  simp only [path,Function.comp_apply,length,volume]
  ring

theorem transform (p : I → V) (T : V → V) {s : ℝ}
    (length : ∀ x y, ‖T x-T y‖ = ‖x-y‖)
    (volume : ∀ x y z w, det (T x-T y) (T z-T x) (T w-T y) =
      s * det (x-y) (z-x) (w-y)) :
    total (T ∘ p) = s * total p := by
  simp only [expand,path_transform p T length volume,Finset.mul_sum]

theorem renumber (p : I → V) (e : J ≃ I) : total (p ∘ e) = total p := by
  have h (i : J) : field (p ∘ e) i = field p (e i) :=
    Equiv.sum_comp e (fun k => ‖p k-p (e i)‖^4 • (p k-p (e i)))
  have q (i j : J) : term (p ∘ e) i j = term p (e i) (e j) := by
    simp only [term,h,Function.comp_apply]
  unfold total
  simp only [q,Equiv.sum_comp e (term p _)]
  exact Equiv.sum_comp e (fun i => ∑ j, term p i j)

theorem zero_of_improper (p : I → V) (T : V → V)
    (length : ∀ x y, ‖T x-T y‖ = ‖x-y‖)
    (volume : ∀ x y z w, det (T x-T y) (T z-T x) (T w-T y) =
      -1 * det (x-y) (z-x) (w-y))
    (e : Equiv.Perm I) (match_sites : T ∘ p = p ∘ e) : total p = 0 := by
  have h := transform p T length volume
  rw [match_sites,renumber] at h
  linarith

assert_kernel_only reverse
assert_kernel_only expand
assert_kernel_only path_transform
assert_kernel_only transform
assert_kernel_only renumber
assert_kernel_only zero_of_improper
end
end TetraStereo.Combinatorics.Universal.Mode.Hand
