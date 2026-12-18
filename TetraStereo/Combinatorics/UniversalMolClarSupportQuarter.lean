import TetraStereo.Combinatorics.UniversalMolClarSupportIsometry

/-! # A quarter turn sends the two measured axes to the two ladder combinations

After this rotation the X generator is the sum of the ladders and the
Z generator is minus i times their difference.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
def quarter := rot Complex.I

theorem quarter_orthogonal : Ortho quarter 1 := by
  have e : Dimer.d ^ 2 = (2 : ℂ)⁻¹ := by rw [pow_two,Dimer.d_sq]
  refine ⟨one_ne_zero,?_⟩
  funext i j
  cases i <;> cases j <;> simp [pull,form,eye,quarter,rot,scaled] <;>
    ring_nf <;> norm_num [e,Complex.I_sq]

theorem quarter_x (a b : Bool) : quarter (!a) b = quarter a (!b) := by
  cases a <;> cases b <;> simp [quarter,rot]

theorem quarter_z (a b : Bool) :
    parity a * quarter a b = -Complex.I * parity b * quarter a (!b) := by
  cases a <;> cases b <;> simp [quarter,rot,parity] <;> ring_nf <;> norm_num [Complex.I_sq]

variable {V : Type*} [Fintype V] [DecidableEq V] {f : Spin V → ℂ}

def diagonalZ (f : Spin V → ℂ) (x : Spin V) := magnet x * f x

theorem power_x (i : V) (x y : Spin V) :
    power V quarter (flipAt i x) y = power V quarter x (flipAt i y) := by
  apply prod_congr rfl
  intro j _
  by_cases n : j = i
  · rw [n,flip_here,flip_here]
    exact quarter_x _ _
  · rw [flip_away n,flip_away n]

theorem power_z (i : V) (x y : Spin V) :
    parity (x i) * power V quarter x y =
      -Complex.I * parity (y i) * power V quarter x (flipAt i y) := by
  simp only [power,tens]
  rw [← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase univ (fun j => quarter (x j) (flipAt i y j)) (mem_univ i),
    flip_here,← mul_assoc,quarter_z,← mul_assoc]
  congr 1
  exact prod_congr rfl fun j m => by rw [flip_away (mem_erase.mp m).1]

theorem turn_x (f : Spin V → ℂ) :
    turn quarter (collective univ f) = ladder false (turn quarter f) + ladder true (turn quarter f) := by
  rw [← ladder_add]
  funext y
  simp only [turn_apply,collective,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_flip i (fun x => f (flipAt i x) * power V quarter x y)]
  exact sum_congr rfl fun x _ => by rw [flip_twice,power_x]

theorem turn_z (f : Spin V → ℂ) (y : Spin V) :
    turn quarter (diagonalZ f) y =
      -Complex.I * (ladder false (turn quarter f) y - ladder true (turn quarter f) y) := by
  simp only [turn_apply,diagonalZ,magnet,sum_mul,ladder_apply,← sum_sub_distrib,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  calc
    _ = -Complex.I * parity (y i) * ∑ x, f x * power V quarter x (flipAt i y) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [mul_comm (parity (x i)),mul_assoc,power_z]
      ring
    _ = _ := by cases y i <;> simp [parity,mul_sum]

omit [DecidableEq V] in
theorem diagonal_zero : diagonalZ f = 0 ↔ Balanced univ f := by
  constructor
  · intro h x n
    exact (mul_eq_zero.mp (congrFun h x)).resolve_right n
  intro h
  funext x
  change charge univ x * f x = 0
  by_cases n : f x = 0
  · rw [n,mul_zero]
  rw [h x n,zero_mul]

theorem ground_iff : Ground (turn quarter f) ↔ Regular univ f := by
  have q := turn_injective (V := V) quarter_orthogonal
  constructor
  · rintro ⟨u,v⟩
    refine ⟨fun x y e => congrArg f (funext fun j => e j (mem_univ _)),diagonal_zero.mp (q ?_),q ?_⟩
    · funext x
      rw [turn_z,u,v,map_zero,Pi.zero_apply,sub_zero,mul_zero]
    · rw [turn_x,u,v,map_zero,zero_add]
  intro h
  have p := turn_x f
  rw [h.zero,map_zero] at p
  have d : ladder false (turn quarter f) = ladder true (turn quarter f) := by
    funext x
    have k := turn_z f x
    rw [diagonal_zero.mpr h.balanced,map_zero,Pi.zero_apply] at k
    exact sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  rw [← d] at p
  have k : ladder false (turn quarter f) = 0 := by
    funext x
    exact add_self_eq_zero.mp (congrFun p.symm x)
  exact ⟨k,d.symm.trans k⟩

assert_kernel_only turn_x
assert_kernel_only turn_z
assert_kernel_only ground_iff
end
end TetraStereo.Clar.Support
