import TetraStereo.Combinatorics.UniversalMolClarChirality

/-! # Sharp one-axis count and the boundary of the singlet hypothesis -/
namespace TetraStereo.Clar.Quantum
open Finset Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] [DecidableEq D]

theorem family_exhausts (z : Spin J) (R : Obs (Lab J D)) :
    AxisFiber (familyState D z) R ↔ ∃ w : Spin J, gram (familyState D w) = R := by
  have nz : phaseKet z ≠ 0 := by
    intro h
    have e := family_normal (D := D) z
    rw [familyState,prepare,mass_attach,compress,read_vector,h] at e
    simp [form] at e
  obtain ⟨n,hn,S,card,spec⟩ := axis_count D nz
  let A := univ.image (fun w : Spin J => gram (familyState D w))
  have c : A.card = 2 ^ Fintype.card J := by
    unfold A
    rw [card_image_of_injective _ (family_inj D)]
    simp [Spin]
  have inc : A ⊆ S := by
    intro r hr
    obtain ⟨w,_,rfl⟩ := mem_image.mp hr
    exact (spec _).mpr ⟨familyState D w,singlet _,family_same z w,rfl⟩
  have eq : S = A := (eq_of_subset_of_card_le inc (by
    rw [card,c];exact Nat.pow_le_pow_right (by decide) hn)).symm
  change AxisFiber (prepare D (vector (phaseKet z))) R ↔ _
  rw [← spec,eq]
  simp [A]

theorem family_two (z w : Spin J) : Physical 2 (familyState D z) (familyState D w) := by
  apply tagged_iff.mpr
  apply (through_iff Ring.reach Ring.cheap).mpr
  intro a ha
  apply (same_z_iff.mp (family_same (D := D) z w)) a
  intro j e
  have low : price (a j) ≤ cost a := by
    rw [local_cost]
    exact single_le_sum (f := fun i => price (a i)) (fun _ _ => Nat.zero_le _) (mem_univ j)
  rw [e,price] at low
  omega

namespace Counterexample
abbrev OneRing := Lab Unit Empty
def fixed : Spin Unit → ℂ := fun x => if x () then 0 else (Real.sqrt 8 : ℂ)⁻¹
def target : Ens OneRing 1 := prepare Empty (vector fixed)
def address (n : Fin 64) : OneRing := (fun _ => Ring.bits n,Empty.elim)
def rival : Ens OneRing 1 := fun x i => if x = address 42 then -target x i else target x i

theorem identical : SameZ target rival := by
  intro x
  by_cases e : x = address 42 <;> simp [gram,rival,e]

theorem target_word (n : Fin 64) :
    target (address n) 0 = (Real.sqrt 8 : ℂ)⁻¹ * Ring.A (Ring.bits n) := by
  have part (a : Spin Unit) :
      fixed a * power Unit Ring.V a (fun _ => Ring.bits n) =
      if a = (fun _ => false) then (Real.sqrt 8 : ℂ)⁻¹ * Ring.A (Ring.bits n) else 0 := by
    have e : a = fun _ => a () := by funext x;cases x;rfl
    rw [e]
    cases b : a () <;> simp [fixed,power,tens,Ring.V,Ring.adjust,Ring.raw,funext_iff]
  change (∑ a, fixed a * power Unit Ring.V a (fun _ => Ring.bits n)) * tailKet Empty Empty.elim = _
  simp only [part]
  simp [tailKet,power,tens]

theorem distinct : gram target ≠ gram rival := by
  have n : address 21 ≠ address 42 := by
    intro e
    have t := congrArg (fun x : OneRing => Ring.number (x.1 ())) e
    change Ring.number (Ring.bits 21) = Ring.number (Ring.bits 42) at t
    rw [Ring.bits_ok,Ring.bits_ok] at t
    contradiction
  have h : Ring.A (Ring.bits 21) = -1 ∧ Ring.A (Ring.bits 42) = 1 := by decide +kernel
  intro bad
  have e := congrFun (congrFun bad (address 21)) (address 42)
  simp [gram,rival,n,target_word,h.1,h.2] at e
  have z : (Real.sqrt 8 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp at e
  norm_num at e

theorem unit : read target eye = 1 ∧ read rival eye = 1 := by
  have e : (Real.sqrt 8 : ℂ) * (Real.sqrt 8 : ℂ) = 8 := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← identical.agree diagonal_eye,and_self,target,prepare,mass_attach,compress,
    (ortho_power Ring.ortho).2,read_vector]
  have f : form fixed fixed eye = (8 : ℂ)⁻¹ := by
    rw [form_eye,sum_eq_single_of_mem (fun _ => false) (mem_univ _)]
    · simp [fixed,← mul_inv,e]
    · intro a _ ne
      have t : a () = true := by
        by_contra! g
        apply ne
        funext i
        cases i
        simpa using g
      simp [fixed,t]
  rw [← read_vector,read,pair_scaled,← read,read_vector,f]
  norm_num

theorem outside : ¬ Singlet rival := by
  intro h
  exact distinct (confine_real (x := fixed) (by intro x;cases e : x () <;> simp [fixed,e]) h identical)

assert_kernel_only unit
assert_kernel_only identical
assert_kernel_only distinct
assert_kernel_only outside
end Counterexample

assert_kernel_only family_exhausts
assert_kernel_only family_two
end
end TetraStereo.Clar.Quantum
