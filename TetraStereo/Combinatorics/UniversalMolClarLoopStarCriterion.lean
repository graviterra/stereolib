import TetraStereo.Combinatorics.UniversalMolClarLoopStarOptimal

/-! # When is the whole three-matching circle computationally invisible?

The same compatibility-column condition is necessary even after
independent normalization. The uniform anchor has nonzero fixed
amplitude and therefore fixes any proportionality constant.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter Bonds
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {P Q R : Perm I} {u v : ℂ}

theorem raw_conj (P Q R : Perm I) (u : ℂ) (x : Bits I) :
    Complex.normSq (raw P Q R (conj u) x) = Complex.normSq (raw P Q R u x) := by
  rw [← raw_real,Complex.normSq_conj]

theorem Coincident.raw_eq (h : Coincident P Q R) (hu : u * conj u = 1) (hv : v * conj v = 1)
    (x : Bits I) : Complex.normSq (raw P Q R u x) = Complex.normSq (raw P Q R v x) := by
  have e := (h.raw_z hu x).trans (h.raw_z hv x).symm
  simp only [gram,vector,Fintype.sum_unique] at e
  exact Complex.ofReal_injective (by rw [Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_conj_mul_self,e])

private theorem phases (hu : u * conj u = 1) (hv : v * conj v = 1) (b : Bool)
    (e : Complex.normSq (1 + u * (if b then 1 else -1)) =
      Complex.normSq (1 + v * (if b then 1 else -1))) : u.re = v.re := by
  have eq := congrArg Complex.ofReal e
  rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self] at eq
  have h : u + conj u = v + conj v := by
    cases b <;> simp only [Bool.false_eq_true,if_false,if_true,map_add,map_mul,map_neg,map_one] at eq
    · linear_combination -eq + hu - hv
    · linear_combination eq - hu + hv
  have m := congrArg Complex.re h
  simp only [Complex.add_re,Complex.conj_re] at m
  linear_combination m / 2

theorem raw_iff (P Q R : Perm I) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    (∀ x, Complex.normSq (raw P Q R u x) = Complex.normSq (raw P Q R v x)) ↔
      Coincident P Q R ∨ u.re = v.re := by
  constructor
  · intro e
    by_cases same : u.re = v.re
    · exact .inr same
    left
    intro z hz
    let x := flipped z
    have t : flipped x = z := by funext j;cases j <;> simp [x,flipped]
    have p : accepts P x := by rw [accepts,t]; exact hz
    suffices accepts Q x ↔ accepts R x by simpa [accepts,t] using this
    have m := e x
    by_cases q : accepts Q x
    · by_cases r : accepts R x
      · exact iff_of_true q r
      exfalso
      apply same
      apply phases hu hv true
      simp only [raw,residual,bond_off r,sub_zero,bond_of q,← bond_of p] at m
      have k (a b : ℂ) : a + b * a = a * (1 + b * 1) := by ring
      rw [k _ u,k _ v,map_mul,map_mul] at m
      exact mul_left_cancel₀ (Complex.normSq_pos.mpr (bond_ne p)).ne' m
    by_cases r : accepts R x
    · exfalso
      apply same
      apply phases hu hv false
      simp only [raw,residual,bond_off q,zero_sub,bond_of r,← bond_of p] at m
      have k (a b : ℂ) : a + b * -a = a * (1 + b * -1) := by ring
      rw [k _ u,k _ v,map_mul,map_mul] at m
      exact mul_left_cancel₀ (Complex.normSq_pos.mpr (bond_ne p)).ne' m
    exact iff_of_false q r
  rintro (h|h)
  · exact h.raw_eq hu hv
  rcases (Circle.re_iff hu hv).mp h with rfl|rfl
  · exact fun _ => rfl
  exact fun x => (raw_conj P Q R u x).symm

variable [DecidableEq I]

def total (P Q R : Perm I) (u : ℂ) := ∑ x, Complex.normSq (raw P Q R u x)
def law (P Q R : Perm I) (u : ℂ) (x : Bits I) :=
  Complex.normSq (raw P Q R u x) / total P Q R u

theorem total_pos (P Q R : Perm I) (u : ℂ) : 0 < total P Q R u := by
  refine sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨anchor I,mem_univ _,?_⟩
  rw [raw_anchor]
  exact Complex.normSq_pos.mpr (bond_ne (anchor_fits _))

theorem law_iff (P Q R : Perm I) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    law P Q R u = law P Q R v ↔ Coincident P Q R ∨ u.re = v.re := by
  rw [← raw_iff P Q R hu hv]
  constructor
  · intro e x
    have a := congrFun e (anchor I)
    rw [law,law,raw_anchor,raw_anchor,div_eq_div_iff (total_pos P Q R u).ne'
      (total_pos P Q R v).ne'] at a
    have a := (mul_left_cancel₀ (Complex.normSq_pos.mpr (bond_ne (anchor_fits P))).ne' a).symm
    have b := congrFun e x
    rwa [law,law,a,div_left_inj' (total_pos P Q R v).ne'] at b
  intro e
  funext x
  simp only [law,total,e]

theorem law_constant (P Q R : Perm I) :
    (∀ u : ℂ, u * conj u = 1 → law P Q R u = law P Q R 1) ↔ Coincident P Q R := by
  constructor
  · intro e
    exact ((law_iff P Q R (by simp) (by simp)).mp (e (-1) (by simp))).resolve_right (by norm_num)
  exact fun h _ hu => (law_iff P Q R hu (by simp)).mpr (.inl h)

assert_kernel_only raw_iff
assert_kernel_only law_iff
assert_kernel_only law_constant
end
end TetraStereo.Clar.Star
