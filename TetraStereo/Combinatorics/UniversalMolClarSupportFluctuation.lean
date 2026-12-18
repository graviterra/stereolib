import TetraStereo.Combinatorics.UniversalMolClarSupportWeights

/-! # A local second-moment identity for singlets

On a locally constant word two distinct flips in the block change total
magnetization. Moving the spectator flip sum across the restricted inner
product therefore leaves only the diagonal terms. This proves the needed
fluctuation estimate without invoking a representation theorem.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [DecidableEq V] {S K T : Finset V} {i j : V}
  {f : Spin V → ℂ} {x : Spin V}

theorem parity_toggle (u : Bool) : parity (!u) = -parity u := by
  cases u <;> simp [parity]

theorem charge_flip (m : i ∈ S) (x : Spin V) :
    charge S (flipAt i x) = charge S x - 2 * parity (x i) := by
  have e : ∑ j ∈ S.erase i, parity (flipAt i x j) = ∑ j ∈ S.erase i, parity (x j) :=
    sum_congr rfl fun _ hj => by rw [flip_away (mem_erase.mp hj).1]
  rw [charge,← add_sum_erase _ _ m,e,flip_here,parity_toggle,
    charge,← add_sum_erase _ _ m]
  ring

theorem double_forbidden (h : Balanced S f) (v : f x ≠ 0)
    (mi : i ∈ S) (mj : j ∈ S) (n : j ≠ i) (e : x i = x j) :
    f (flipAt j (flipAt i x)) = 0 := by
  by_contra w
  have l := h _ w
  rw [charge_flip mj,charge_flip mi,flip_away n,h x v,e] at l
  cases u : x j <;> norm_num [u,parity] at l

theorem Uniform.twice (u : Uniform K x) (k : K ⊆ S) (h : Balanced S f)
    (v : f x ≠ 0) : collective K (collective K f) x = (K.card : ℂ) * f x := by
  have b (i) (m : i ∈ K) : collective K f (flipAt i x) = f x := by
    rw [collective,sum_eq_single_of_mem i m,flip_twice]
    exact fun j t n => double_forbidden h v (k m) (k t) n (u i m j t)
  rw [collective,sum_congr rfl b,sum_const,nsmul_eq_mul]

theorem flip_commute (i j : V) (x : Spin V) :
    flipAt i (flipAt j x) = flipAt j (flipAt i x) := by
  funext a
  by_cases e : a = i <;> by_cases q : a = j <;> simp only [flipAt,e,q] <;> simp_all

theorem collective_commute (K T : Finset V) (f : Spin V → ℂ) :
    collective K (collective T f) = collective T (collective K f) := by
  funext x
  simp only [collective]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg f (flip_commute _ _ _)

theorem collective_neg (K : Finset V) (f : Spin V → ℂ) :
    collective K (-f) = -collective K f := by
  funext x
  simp [collective]

theorem Regular.complement (h : Regular S f) (k : K ⊆ S) :
    collective (S \ K) f = -collective K f := by
  funext x
  exact eq_neg_of_add_eq_zero_left ((sum_sdiff k).trans (congrFun h.zero x))

theorem Regular.complement_twice (h : Regular S f) (k : K ⊆ S) :
    collective (S \ K) (collective (S \ K) f) = collective K (collective K f) := by
  rw [h.complement k,collective_neg,collective_commute,h.complement k,collective_neg,neg_neg]

theorem Uniform.outside (u : Uniform K x) (n : j ∉ K) : Uniform K (flipAt j x) := by
  intro a ha b hb
  rw [flip_away (show a ≠ j by rintro rfl;exact n ha),
    flip_away (show b ≠ j by rintro rfl;exact n hb),u a ha b hb]

variable [Fintype V]

def localPair (K : Finset V) (f g : Spin V → ℂ) := ∑ x ∈ shell K, f x * conj (g x)

theorem local_adjoint (n : ∀ j ∈ T, j ∉ K) (f g : Spin V → ℂ) :
    localPair K (collective T f) g = localPair K f (collective T g) := by
  simp only [localPair,collective,map_sum,sum_mul,mul_sum]
  rw [sum_comm,sum_comm (s := shell K)]
  apply sum_congr rfl
  intro j m
  have move : ∀ x ∈ shell K, flipAt j x ∈ shell K :=
    fun _ hx => mem_shell.mpr ((mem_shell.mp hx).outside (n j m))
  refine sum_bij (fun x _ => flipAt j x) move
    (fun _ _ _ _ e => (flipEquiv j).injective e)
    (fun x hx => ⟨_,move x hx,flip_twice j x⟩) ?_
  intro x _
  rw [flip_twice]

theorem local_variance (h : Regular S f) (k : K ⊆ S) :
    ∑ x ∈ shell K, Complex.normSq (collective K f x) =
      (K.card : ℝ) * ∑ x ∈ shell K, Complex.normSq (f x) := by
  have e := local_adjoint (T := S \ K) (K := K)
    (fun _ m => (mem_sdiff.mp m).2) (collective (S \ K) f) f
  rw [h.complement_twice k,h.complement k] at e
  have z : localPair K (collective K f) (collective K f) =
      localPair K (collective K (collective K f)) f := by
    simpa only [localPair,Pi.neg_apply,map_neg,neg_mul,mul_neg,neg_neg] using e.symm
  apply Complex.ofReal_injective
  calc
    _ = localPair K (collective K f) (collective K f) := by
        simp only [localPair,Complex.ofReal_sum,Complex.normSq_eq_conj_mul_self,mul_comm]
    _ = _ := by
      rw [z,localPair,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,mul_sum]
      apply sum_congr rfl
      intro x hx
      by_cases v : f x = 0
      · simp [v]
      rw [(mem_shell.mp hx).twice k h.balanced v,Complex.normSq_eq_conj_mul_self]
      ring

theorem local_mass (h : Regular S f) (k : K ⊆ S) (s : Symmetric K f) (m : i ∈ K) :
    (K.card : ℝ) * ∑ x ∈ shell K, Complex.normSq (f (flipAt i x)) =
      ∑ x ∈ shell K, Complex.normSq (f x) := by
  have n : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_ne_zero.mpr ⟨i,m⟩)
  apply mul_left_cancel₀ n
  rw [← local_variance h k,← mul_assoc,mul_sum]
  apply sum_congr rfl
  intro x hx
  have e (j : V) (t : j ∈ K) := s.flat (mem_shell.mp hx) t m
  rw [collective,sum_congr rfl e,sum_const,nsmul_eq_mul,
    Complex.normSq_mul,Complex.normSq_natCast]

assert_kernel_only local_variance
assert_kernel_only local_mass
end
end TetraStereo.Clar.Support
