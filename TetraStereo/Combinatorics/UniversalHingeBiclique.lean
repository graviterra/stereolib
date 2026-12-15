import TetraStereo.Combinatorics.UniversalHingeSpatial

/-! # Equal spans are impossible on K₃,₃ in three dimensions

Each triple would consist of three distinct points on a sphere about
any opposite site. Such a triple spans a plane. But equal cross-distances
force every chord of one triple to be normal to the other plane. No
assumption on the common radius or separations within a part is needed. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

theorem equidistant_dot (a b x : V) (h : ‖b-x‖^2 = ‖a-x‖^2) :
    ‖b-a‖^2 = 2 * ⟪b-a,x-a⟫_ℝ := by
  have d := norm_sub_sq_real (b-a) (x-a)
  rw [sub_sub_sub_cancel_right,h,norm_sub_rev x a] at d
  linarith

theorem sphere_bent (a b c x : V) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (h : ‖b-x‖^2 = ‖a-x‖^2) (g : ‖c-x‖^2 = ‖a-x‖^2) : Bent a b c := by
  intro e
  obtain ⟨t,he⟩ := parallel_of_normal_zero (sub_ne_zero.mpr ab.symm) e
  have u := equidistant_dot a b x h
  have v := equidistant_dot a c x g
  rw [he,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,real_inner_smul_left] at v
  have eq : t * (t-1) * ‖b-a‖^2 = 0 := by linear_combination v - t*u
  have nz := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr ab.symm))
  rcases mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right nz) with z|z
  · rw [z,zero_smul,sub_eq_zero] at he
    exact ac he.symm
  rw [sub_eq_zero.mp z,one_smul] at he
  exact bc (sub_left_injective he).symm

theorem biclique_impossible (p q : Fin 3 → V) (r : ℝ)
    (hp : Function.Injective p) (hq : Function.Injective q)
    (eq : ∀ i j, ‖p i-q j‖^2 = r) : False := by
  have P : Bent (p 0) (p 1) (p 2) :=
    sphere_bent _ _ _ (q 0) (hp.ne (by decide)) (hp.ne (by decide)) (hp.ne (by decide))
      ((eq 1 0).trans (eq 0 0).symm) ((eq 2 0).trans (eq 0 0).symm)
  have Q : Bent (q 0) (q 1) (q 2) := by
    apply sphere_bent _ _ _ (p 0) (hq.ne (by decide)) (hq.ne (by decide)) (hq.ne (by decide))
    · rw [norm_sub_rev (q 1),norm_sub_rev (q 0),eq,eq]
    rw [norm_sub_rev (q 2),norm_sub_rev (q 0),eq,eq]
  have orth (i j : Fin 3) : ⟪q j-q 0,p i-p 0⟫_ℝ = 0 := by
    have chord (k : Fin 3) :=
      equidistant_dot (p 0) (p i) (q k) ((eq i k).trans (eq 0 k).symm)
    rw [real_inner_comm,← sub_sub_sub_cancel_right (q j) (q 0) (p 0),inner_sub_right]
    linarith only [chord 0,chord j]
  let n := cp (p 1-p 0) (p 2-p 0)
  have axis (j : Fin 3) : ∃ t : ℝ, q j-q 0 = t • n := by
    apply parallel_of_normal_zero P
    have swap (v : V) : cp n v = -cp v n := by ext i; fin_cases i <;> simp [cp] <;> ring
    change cp n (q j-q 0) = 0
    rw [swap]
    unfold n
    rw [triple_cp,orth,orth,zero_smul,zero_smul,sub_self,neg_zero]
  obtain ⟨u,hu⟩ := axis 1
  obtain ⟨v,hv⟩ := axis 2
  apply Q
  rw [hu,hv]
  ext i
  fin_cases i <;> simp [cp] <;> ring

assert_kernel_only equidistant_dot
assert_kernel_only sphere_bent
assert_kernel_only biclique_impossible
end
end TetraStereo.Combinatorics.Universal.Hinge
