import TetraStereo.Combinatorics.UniversalOrbitFingerprintPolyRows

/-!
# Triangular samples determine all rows, with multiplicity

The coefficient of s^n is already known. After all coefficients
above s^i agree, each t needs only the samples s = 0 through i to
identify the coefficient of s^i. Its degree in t is at most
(n-i)(d-1). Thus the total number of probes is n+(d-1)n(n+1)/2.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
open Polynomial
noncomputable section

variable {xs ys : List (List ℝ)} {d : ℕ}

theorem bundle_perm (e : xs.Perm ys) : bundle xs = bundle ys :=
  (e.map fun x => X - C (code x)).prod_eq

theorem bundle_injective (hx : ∀ x ∈ xs, x.length = d)
    (hy : ∀ y ∈ ys, y.length = d) (e : bundle xs = bundle ys) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil =>
    have h := congrArg natDegree e
    rw [bundle_degree,bundle_degree] at h
    have y : ys = [] := by simpa using h.symm
    rw [y]
  | cons x xs ih =>
    have root := congrArg (eval (code x)) e
    rw [bundle_cons,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,bundle,
      eval_list_prod] at root
    obtain ⟨f,mem,z⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp root.symm)
    obtain ⟨y,hy',rfl⟩ := List.mem_map.mp mem
    rw [eval_sub,eval_X,eval_C,sub_eq_zero] at z
    rw [List.forall_mem_cons] at hx
    have eq := code_inj (hx.1.trans (hy _ hy').symm) z
    subst y
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hy'
    have p : (a ++ x :: b).Perm (x :: (a ++ b)) := List.perm_middle
    rw [bundle_cons,bundle_perm p,bundle_cons] at e
    have same := mul_left_cancel₀ (monic_X_sub_C _).ne_zero e
    have rest : ∀ y ∈ a ++ b, y.length = d :=
      fun y h => hy y (p.mem_iff.mpr (List.mem_cons_of_mem _ h))
    exact (List.Perm.cons x (ih hx.2 rest same)).trans p.symm

variable (hx : ∀ x ∈ xs, x.length = d) (hy : ∀ y ∈ ys, y.length = d)
  (hl : xs.length = ys.length)
  (h : ∀ s t : ℕ, s < xs.length → t ≤ (xs.length - s)*(d-1) → probe xs s t = probe ys s t)

include hx hy hl h

theorem triangle_eq : bundle xs = bundle ys := by
  suffices all : ∀ k i : ℕ, xs.length ≤ i+k → (bundle xs).coeff i = (bundle ys).coeff i from
    Polynomial.ext fun i => all xs.length i (by omega)
  intro k
  induction k with
  | zero =>
    intro i le
    rcases eq_or_lt_of_le (show xs.length ≤ i by omega) with eq|lt
    · rw [← eq,bundle_top,hl,bundle_top]
    rw [coeff_eq_zero_of_natDegree_lt (by rw [bundle_degree]; exact lt),
      coeff_eq_zero_of_natDegree_lt (by rw [bundle_degree,← hl]; exact lt)]
  | succ k ih =>
    intro i le
    by_cases enough : xs.length ≤ i+k
    · exact ih i enough
    apply grid_eq ((xs.length-i)*(d-1)) (bundle_coeff_degree hx _)
      (by rw [hl]; exact bundle_coeff_degree hy _)
    intro t ht
    let p := (bundle xs).map (evalRingHom (t:ℝ))
    let q := (bundle ys).map (evalRingHom (t:ℝ))
    have lim : (p-q).natDegree ≤ i := by
      apply natDegree_le_iff_coeff_eq_zero.mpr
      intro j hj
      unfold p q
      rw [coeff_sub,coeff_map,coeff_map,ih j (by omega),sub_self]
    have peq : p = q := by
      apply sub_eq_zero.mp
      apply grid_eq i lim (by simp)
      intro s hs
      unfold p q
      rw [eval_sub,bundle_eval,bundle_eval,eval_zero,sub_eq_zero]
      exact h s t (by omega) (ht.trans (Nat.mul_le_mul_right _ (by omega)))
    have c := congrArg (fun z => Polynomial.coeff z i) peq
    simp only [p,q,coeff_map] at c
    exact c

theorem perm_triangle : xs.Perm ys :=
  bundle_injective hx hy (triangle_eq hx hy hl h)

theorem match_triangle : ∀ x ∈ xs, x ∈ ys :=
  fun _ => (perm_triangle hx hy hl h).mem_iff.mp

assert_kernel_only bundle_perm
assert_kernel_only bundle_injective
assert_kernel_only triangle_eq
assert_kernel_only perm_triangle
assert_kernel_only match_triangle
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Fingerprint
