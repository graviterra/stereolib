import TetraStereo.Combinatorics.FourLawUBridge

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

namespace Law

namespace Spectral
namespace Anchor
namespace Resolve
open Select
open scoped Classical
variable {n k : ℕ} [NeZero n] {x y : ZMod n → Bool} {f : Scalar n}
variable {r : ℕ} {F : Fin r → Scalar n}

abbrev Data (n : ℕ) := {L : List (ZMod n) // L.length + 1 = 6} → ℕ

def query (D : Data n) (L : List (ZMod n)) : ℕ :=
  match List.replicate (6-L.length) 0 ++ L with
  | [] => 0
  | a::M => if h : M.length + 1 = 6 then D ⟨M.map (·-a),by simpa using h⟩ else 0

def evenRead (D : Data n) (L : List (ZMod n)) : ℚ :=
  (n:ℚ)*n - 2 * query D L - n

omit [NeZero n] in
theorem repeat_sign (z : Word n) (L : List (ZMod n)) (t : ℕ) (e : Even t) :
    product (List.replicate t 0 ++ L) z = product L z := by
  obtain ⟨j,rfl⟩ := e
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [show j.succ + j.succ = (j+j)+1+1 by omega]
    rw [List.replicate_succ,List.replicate_succ,List.cons_append,List.cons_append,
      cons_prod,cons_prod,← mul_assoc,spin_sq,one_mul,ih]

theorem query_eq (L : List (ZMod n)) (le : L.length ≤ 6) (ev : Even L.length) :
    (evenRead (parityCounts 6 x) L : ℝ) = scan L x - n := by
  have len : (List.replicate (6-L.length) (0:ZMod n) ++ L).length = 6 := by simp;omega
  have eq : scan (List.replicate (6-L.length) 0 ++ L) x = scan L x := by
    have e : Even (6-L.length) := by obtain ⟨i,hi⟩ := ev; exact ⟨3-i,by omega⟩
    simp only [scan,repeat_sign _ _ _ e]
  rw [← eq,evenRead,query]
  generalize List.replicate (6-L.length) (0:ZMod n) ++ L = K at *
  cases K with
  | nil => simp at len
  | cons a K =>
    rw [List.length_cons] at len
    simp only [dif_pos len]
    rw [TetraStereo.Four.shift, count_scan]
    simp [parityCounts]

variable [Fact p.Prime] {w : Word p}

theorem measure_even (L : List (ZMod p)) (le : L.length ≤ 6) (ev : Even L.length) :
    (evenRead (parityCounts 6 w) L : ℝ) = total (product L) w := by
  rw [query_eq L le ev,scan,Fintype.sum_eq_add_sum_subtype_ne _ 0]
  have c (a : ZMod p) : product L (step a 0 w) = 1 := by
    have eq : product L (step a 0 w) = spin (w a) ^ L.length := by
      simp [product,step,List.map_const']
    obtain ⟨j,hj⟩ := ev
    rw [eq,hj,← two_mul,pow_mul,sq,spin_sq,one_pow]
  simp only [c,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,add_sub_cancel_left]
  unfold total Mount
  rw [Fintype.sum_prod_type]
  exact (Equiv.sum_comp unitsEquivNeZero
    (fun d : {d : ZMod p // d ≠ 0} => ∑ a, product L (step a d.val w))).symm

assert_kernel_only measure_even

end Resolve
end Anchor
end Spectral

end Law

end
end TetraStereo.Four
