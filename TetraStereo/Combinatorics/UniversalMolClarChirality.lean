import TetraStereo.Combinatorics.UniversalMolClarAxisCount

/-! # Orthogonal maximizers and a simultaneous sign readout

The logical vector on each block is (1, ±i)/4. The factor one quarter
accounts for the squared column norm eight in the actual encoding.
One setting using X,Y,Z on sites 0,1,2 of each ring reveals all labels.
-/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {J D H : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]
  [Fintype H]

def productKet (a : J → H → ℂ) (x : J → H) := ∏ j, a j (x j)

theorem product_form (a b : J → H → ℂ) (M : J → Obs H) :
    form (productKet a) (productKet b) (tens M) = ∏ j, form (a j) (b j) (M j) := by
  simp only [form,productKet,tens,map_prod,← prod_mul_distrib]
  exact sum_prod fun i x y => conj (a i x) * b i y * M i x y

def polar (b x : Bool) : ℂ := if x then Complex.I * sign b / 4 else 1/4
def phaseKet (z : Spin J) := productKet (polar ∘ z)
def familyState (D : Type*) [Fintype D] (z : Spin J) := prepare D (vector (phaseKet z))

theorem polar_form (b c : Bool) :
    form (polar b) (polar c) (pull Ring.V eye) = if b = c then 1 else 0 := by
  rw [Ring.ortho.2]
  cases b <;> cases c <;> simp [form,polar,sign,scaled,eye,map_ofNat] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem polar_z (b c : Bool) (a : Letter) (h : a ≠ Y) :
    form (polar b) (polar b) (pauli a) = form (polar c) (polar c) (pauli a) := by
  have e : Sym (pauli a) := by cases a <;> simp_all [Sym,pauli,entry]
  generalize pauli a = M at e ⊢
  unfold Sym at e
  cases b <;> cases c <;> simp [form,polar,sign,map_ofNat,e] <;> ring

theorem polar_xyz (b : Bool) :
    form (polar b) (polar b) (Ring.M 3) = -Ring.root * (sign b : ℂ) := by
  cases b <;> simp (config := { decide := true }) [form,Ring.M,Ring.observed,Ring.adjust,
      Ring.iphase,Ring.expected,polar,sign,map_ofNat] <;>
    ring_nf <;> norm_num [Complex.I_sq]

theorem family_normal (z : Spin J) : read (familyState D z) eye = 1 := by
  rw [familyState,prepare,mass_attach,compress,read_vector,power,← tens_eye (J := J)
    (H := Ring.State),pull_tens,phaseKet,product_form]
  simp [polar_form]

theorem family_same (z w : Spin J) : SameZ (familyState D z) (familyState D w) := by
  apply same_z_iff.mpr
  intro a ha
  apply Complex.ofReal_injective
  rw [moments,moments,read_vector,read_vector,matrix,phaseKet,phaseKet,product_form,product_form]
  exact prod_congr rfl fun i _ => polar_z (z i) (w i) (a i) (ha i)

theorem family_triple (z : Spin J) (j : J) :
    read (familyState D z) (tensor (insertAt j (matrix Ring.XYZ)) eye) =
      -Ring.root * (sign (z j) : ℂ) := by
  rw [familyState,prepare,read_core,compress,read_vector,power,insertAt,pull_tens,
    phaseKet,product_form,prod_eq_single_of_mem j (mem_univ j)]
  · rw [if_pos rfl]
    exact polar_xyz _
  · intro i _ ne
    rw [if_neg ne,Function.comp_apply,polar_form,if_pos rfl]

theorem family_inj (D : Type*) [Fintype D] [DecidableEq D] :
    Function.Injective (fun z : Spin J => gram (familyState D z)) := by
  intro z w h
  funext i
  have eq := family_triple (D := D) z i
  change gram (familyState D z) = gram (familyState D w) at h
  rw [read,h,← read,family_triple] at eq
  have e := Complex.ofReal_injective (mul_left_cancel₀ (neg_ne_zero.mpr Ring.root_ne) eq)
  cases a : z i <;> cases b : w i <;> first | rfl | norm_num [a,b,sign] at e

theorem lift_form {G L : Type*} [Fintype G] [Fintype L] (V : Code L G) (a b : L → ℂ) :
    form (lift V a) (lift V b) eye = form a b (pull V eye) := by
  rw [form_eye]
  rw [form]
  simp only [pull,form_eye]
  simp only [lift,map_sum,map_mul]
  conv_lhs =>
    enter [2,x]
    rw [sum_mul]
    simp only [mul_sum]
  conv_rhs =>
    simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem family_orthogonal (z w : Spin J) (ne : z ≠ w) :
    form (ket (familyState D z) 0) (ket (familyState D w) 0) eye = 0 := by
  let u (s : Spin J) := lift (power J Ring.V) (phaseKet s)
  have e : form (u z) (u w) eye = 0 := by
    obtain ⟨j,n⟩ := Function.ne_iff.mp ne
    unfold u
    rw [lift_form,power,
      ← tens_eye (J := J) (H := Ring.State),pull_tens,phaseKet,phaseKet,product_form]
    exact prod_eq_zero (mem_univ j) ((polar_form _ _).trans (if_neg n))
  rw [form_eye,Fintype.sum_prod_type]
  change ∑ x, ∑ y : Frozen D, conj (u z x * tailKet D y) * (u w x * tailKet D y) = 0
  rw [form_eye] at e
  calc
    _ = (∑ x, conj (u z x) * u w x) * (∑ y, conj (tailKet D y) * tailKet D y) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by rw [map_mul];ring
    _ = _ := by rw [e,zero_mul]

assert_kernel_only family_normal
assert_kernel_only family_same
assert_kernel_only family_triple
assert_kernel_only family_inj
assert_kernel_only family_orthogonal
end
end TetraStereo.Clar.Quantum
