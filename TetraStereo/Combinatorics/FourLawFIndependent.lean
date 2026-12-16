import TetraStereo.Combinatorics.FourLawFPacking

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
variable {G I : Type} [AddCommGroup G] [Fintype G]
  {x y : G → I → ℂ} {k l : ℕ}

omit [Fintype G] in
theorem eval_sum (s : AddChar G ℂ) (u : I → G) (T : Finset I) :
    s (∑ j ∈ T, u j) = ∏ j ∈ T, s (u j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih => rw [sum_insert hj,prod_insert hj,s.map_add_eq_mul,ih]

theorem independent [Fintype I] {d : ℕ} (r : RankLe G d) (hp : p.Prime)
    (s : I → AddChar G ℂ) (u : I → G)
    (apart : ∀ i j, i ≠ j → s i (u j) = 1)
    (diag : ∀ i, p ∣ orderOf (s i (u i))) :
    Fintype.card I ≤ d := by
  classical
  let v := fun i => (orderOf (s i (u i)) / p) • u i
  have ho (i : I) : orderOf (s i (v i)) = p := by
    unfold v
    rw [AddChar.map_nsmul_eq_pow]
    exact orderOf_pow_orderOf_div (root_order _ _).ne' (diag i)
  let w := fun f : I → Fin p => ∑ i, (f i).val • v i
  have ev (f : I → Fin p) (i : I) : s i (w f) = s i (v i) ^ (f i).val := by
    rw [show w f = ∑ j, (f j).val • v j from rfl,eval_sum,
      prod_eq_single_of_mem i (mem_univ _)]
    · rw [AddChar.map_nsmul_eq_pow]
    intro j _ hji
    unfold v
    rw [AddChar.map_nsmul_eq_pow,AddChar.map_nsmul_eq_pow,apart i j (Ne.symm hji),
      one_pow,one_pow]
  let K : G → Prop := fun a => ∀ i, s i a = 1
  have z : Fintype.card (I → Fin p) ≤ tors G p := by
    apply packing K (by intro i;simp) w
    · intro f g hg i
      rw [AddChar.map_nsmul_eq_pow,AddChar.map_add_eq_mul,hg i,mul_one,ev,
        pow_right_comm,show (s i (v i)) ^ p = 1 by rw [← ho i,pow_orderOf_eq_one],one_pow]
    intro f g a b ha hb e
    funext i
    have t := congrArg (fun x => s i x) e
    simp only [AddChar.map_add_eq_mul,ha i,hb i,mul_one,ev] at t
    apply Fin.ext
    exact pow_injOn_Iio_orderOf (x := s i (v i))
      (by simp [Set.mem_Iio,ho])
      (by simp [Set.mem_Iio,ho]) t
  rw [Fintype.card_fun,Fintype.card_fin] at z
  exact (Nat.pow_le_pow_iff_right hp.one_lt).mp (z.trans (r p hp))

assert_kernel_only independent

end Spectral

end Law

end
end TetraStereo.Four
