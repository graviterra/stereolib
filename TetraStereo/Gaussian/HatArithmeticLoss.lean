import TetraStereo.Gaussian.HatArithmeticPeel
import TetraStereo.Gaussian.HatLabel

/-!
# Graviterra — denominator loss without a choice of normal form

In a group killed by 2^N, any subgroup D has a correction group H
of normalized length at most N/(h+1) times the codimension of D,
such that 2^h(x-z) belongs to D for a suitable z in H, for every x.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] [Finite A] {N : ℕ}

theorem gain (D : AddSubgroup A) (u : A) {k : ℕ}
    (ho : addOrderOf (QuotientAddGroup.mk' D u) = 2^k) :
    size A ↥(AddSubgroup.zmultiples u ⊔ D) - size A D =
      k * (Real.log 2 / Real.log (Nat.card A)) := by
  let q := QuotientAddGroup.mk' D
  let P := AddSubgroup.zmultiples u ⊔ D
  have e : (cosets P D).range = AddSubgroup.zmultiples (q u) := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      obtain ⟨a,ha,b,hb,hab⟩ := AddSubgroup.mem_sup.mp z.property
      obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
      refine AddSubgroup.mem_zmultiples_iff.mpr ⟨m,?_⟩
      change m • q u = q z.val
      rw [← hab,map_add,map_zsmul,show q b = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr hb,add_zero]
    intro hx
    obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact ⟨⟨m • u,AddSubgroup.mem_sup_left
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨m,rfl⟩)⟩,map_zsmul q _ _⟩
  have he := size_cosets A P D
  rw [e,inf_eq_right.mpr (show D ≤ P from le_sup_right)] at he
  refine he.symm.trans ?_
  unfold size
  rw [Nat.card_zmultiples,ho,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,mul_div_assoc]

variable [Nontrivial A]

theorem correction (hN : Killed N A) (h : ℕ) (D : AddSubgroup A) :
    ∃ H : AddSubgroup A, ((h:ℝ)+1) * size A H ≤ (N:ℝ) * (1 - size A D) ∧
      ∀ x : A, ∃ z ∈ H, (2^h : ℕ) • (x-z) ∈ D := by
  classical
  letI : Finite (AddSubgroup A) := Finite.of_injective
    (fun M : AddSubgroup A => (M : Set A)) SetLike.coe_injective
  induction D using WellFoundedGT.induction with
  | ind D ih =>
    obtain ⟨u,k,_,ho,hk⟩ := longest hN D
    by_cases small : k ≤ h
    · refine ⟨⊥,?_,fun x => ⟨0,(⊥ : AddSubgroup A).zero_mem,?_⟩⟩
      · have he : size A ↥(⊥ : AddSubgroup A) = 0 := by simp [size]
        rw [he,mul_zero]
        exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr ((size_sub A D).trans_eq (size_self A)))
      rw [sub_zero]
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change QuotientAddGroup.mk' D _ = _
      rw [map_nsmul,← addOrderOf_dvd_iff_nsmul_eq_zero]
      exact (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (hk x)).trans (pow_dvd_pow _ small)
    let E := AddSubgroup.zmultiples u ⊔ D
    have gt : D < E := by
      refine lt_of_le_of_ne le_sup_right ?_
      intro he
      have hu : u ∈ D := he.symm ▸ (show u ∈ E from AddSubgroup.mem_sup_left
        (AddSubgroup.mem_zmultiples _))
      have h0 : QuotientAddGroup.mk' D u = 0 := (QuotientAddGroup.eq_zero_iff _).mpr hu
      rw [h0,addOrderOf_zero] at ho
      exact (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.ne_zero_of_lt (lt_of_not_ge small))).ne ho
    obtain ⟨H,hH,hx⟩ := ih E gt
    refine ⟨AddSubgroup.zmultiples u ⊔ H,?_,?_⟩
    · obtain ⟨j,hj,ho'⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
        (show addOrderOf (QuotientAddGroup.mk' H u) ∣ 2^N by
          rw [addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,hN,map_zero])
      have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
      have hk' : (h:ℝ)+1 ≤ k := by exact_mod_cast (lt_of_not_ge small : h < k)
      have h1 := mul_le_mul_of_nonneg_left hj' (show 0 ≤ (h:ℝ)+1 by positivity)
      have h2 := mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg (α := ℝ) N)
      have h3 := mul_le_mul_of_nonneg_right (h1.trans h2)
        (div_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (log_pos A).le)
      have he : size A E - size A D = _ := gain D u ho
      have hf := gain H u ho'
      rw [sub_eq_iff_eq_add.mp hf]
      rw [sub_eq_iff_eq_add.mp he] at hH
      linarith only [hH,h3]
    intro x
    obtain ⟨z,hz,hxz⟩ := hx x
    obtain ⟨w,hw,hwz⟩ := peel (le_of_not_ge small) ho (hk (x-z)) hxz
    exact ⟨w+z,AddSubgroup.mem_sup.mpr ⟨w,hw,z,hz,rfl⟩,by
      rw [add_comm w z,← sub_sub]; exact hwz⟩

#print axioms gain
#print axioms correction

end Graviterra.Hat.Arithmetic
