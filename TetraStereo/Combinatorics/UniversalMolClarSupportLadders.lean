import TetraStereo.Combinatorics.UniversalMolClarSupportFluctuation

/-! # Elementary ladder identities on the binary cube

The two oriented flip sums are adjoints. Their commutator is diagonal
with the integer twice-magnetization. These finite identities will give
a spin-gap estimate on every even number of sites.
-/
namespace TetraStereo.Clar.Support
open Finset Quantum
open scoped Classical ComplexConjugate
noncomputable section
variable {V : Type*} [Fintype V]

def level (x : Spin V) : ℤ := ∑ i, if x i then -1 else 1

theorem level_cast (x : Spin V) : (level x : ℂ) = magnet x := by
  simp [level,magnet,parity,apply_ite]

theorem level_eq_count (x : Spin V) :
    level x = Fintype.card V - 2 * ((univ.filter fun i => x i).card : ℤ) := by
  have p (i) : (if x i then -1 else 1 : ℤ) = 1 - 2 * (if x i then 1 else 0) := by
    cases x i <;> norm_num
  simp only [level,p,sum_sub_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul,
    card_univ,mul_one]

theorem level_jump {m : ℕ} (h : Fintype.card V = 2*m) (x : Spin V) :
    level x ≤ -2 ∨ level x = 0 ∨ 2 ≤ level x := by
  rw [level_eq_count,h]
  omega

variable [DecidableEq V] {f g : Spin V → ℂ}

theorem level_flip (i : V) (x : Spin V) :
    level (flipAt i x) = level x + (if x i then 2 else -2) := by
  have h := charge_flip (mem_univ i) x
  change magnet (flipAt i x) = magnet x - _ at h
  rw [← level_cast,← level_cast] at h
  cases e : x i <;> simp [e,parity] at h ⊢
  · exact_mod_cast h
  · exact_mod_cast h

def ladder (u : Bool) : (Spin V → ℂ) →ₗ[ℂ] (Spin V → ℂ) where
  toFun f x := ∑ i, if x i = u then f (flipAt i x) else 0
  map_add' f g := by
    funext x
    rw [Pi.add_apply,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by split <;> simp
  map_smul' c f := by
    funext x
    simp [mul_sum,mul_ite]

theorem ladder_apply (u : Bool) (f : Spin V → ℂ) (x : Spin V) :
    ladder u f x = ∑ i, if x i = u then f (flipAt i x) else 0 := rfl

theorem ladder_adjoint (u : Bool) (f g : Spin V → ℂ) :
    pairing (ladder u f) g = pairing f (ladder (!u) g) := by
  simp only [pairing,ladder_apply,sum_mul,map_sum,mul_sum]
  rw [sum_comm,sum_comm (f := fun x i => f x * conj (if x i = (!u) then g (flipAt i x) else 0))]
  apply sum_congr rfl
  intro i _
  rw [← sum_flip i (fun x => f x * conj (if x i = (!u) then g (flipAt i x) else 0))]
  exact sum_congr rfl fun x _ => by
    simp only [flip_twice,flip_here]
    cases x i <;> cases u <;> simp

theorem ladder_comm (f : Spin V → ℂ) (x : Spin V) :
    ladder false (ladder true f) x - ladder true (ladder false f) x = magnet x * f x := by
  let a (u : Bool) (i j : V) :=
    if x i = u then if flipAt i x j = (!u) then f (flipAt j (flipAt i x)) else 0 else 0
  have expand (u : Bool) : ladder u (ladder (!u) f) x = ∑ i, ∑ j, a u i j := by
    rw [ladder_apply]
    apply sum_congr rfl
    intro i _
    by_cases e : x i = u <;> simp [a,e,ladder_apply]
  change ladder false (ladder (!false) f) x - ladder true (ladder (!true) f) x = _
  rw [expand,expand,sum_comm (f := a true),← sum_sub_distrib,magnet,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← sum_sub_distrib,sum_eq_single_of_mem i (mem_univ _)]
  · simp only [a,flip_here,flip_twice]
    cases x i <;> simp [parity]
  intro j _ n
  simp only [a,flip_away n,flip_away n.symm,flip_commute i j]
  cases x i <;> cases x j <;> simp

theorem ladder_mass (f : Spin V → ℂ) :
    mass (ladder true f) - mass (ladder false f) =
      ∑ x, (level x : ℝ) * Complex.normSq (f x) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub,← pair_self,← pair_self]
  have p := ladder_adjoint false (ladder true f) f
  have q := ladder_adjoint true (ladder false f) f
  change _ = pairing (ladder true f) (ladder true f) at p
  change _ = pairing (ladder false f) (ladder false f) at q
  rw [← p,← q,pairing,pairing,← sum_sub_distrib,Complex.ofReal_sum]
  apply sum_congr rfl
  intro x _
  rw [← sub_mul,ladder_comm,Complex.ofReal_mul,Complex.ofReal_intCast,
    level_cast,Complex.normSq_eq_conj_mul_self]
  ring

theorem ladder_add (f : Spin V → ℂ) :
    collective univ f = ladder false f + ladder true f := by
  funext x
  rw [collective,Pi.add_apply,ladder_apply,ladder_apply,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by cases x i <;> simp

assert_kernel_only level_flip
assert_kernel_only ladder_adjoint
assert_kernel_only ladder_comm
assert_kernel_only ladder_mass
end
end TetraStereo.Clar.Support
