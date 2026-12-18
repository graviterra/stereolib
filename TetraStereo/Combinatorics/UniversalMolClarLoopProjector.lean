import TetraStereo.Combinatorics.UniversalMolClarLoopEvents

/-! # The joint spectator event as physical one-spin projectors

The selected operator is the tensor product of two X-positive
projectors and 48 computational projectors. Its expectation is
exactly the squared overlap used in the event formula.
-/
namespace TetraStereo.Clar.Circle
open Finset Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 450000

def sitesX : Finset Position := {.inl 10,.inr 8}
def fixedBit : State := Sum.elim (fun _ => false) (fun _ => true)
def holds (x : State) := ∀ j, j ∉ sitesX → x j = fixedBit j

def positive : Obs Bool := scaled (1/2) (eye + pauli X)
def measured (j : Position) := if j ∈ sitesX then positive else single (fixedBit j) (fixedBit j)

theorem positive_entry (a b : Bool) : positive a b = 1/2 := by
  cases a <;> cases b <;> simp [positive,scaled,eye,pauli,Inertia.entry]

theorem holds_observed (l r : Bool) : holds (observed l r) := by
  rintro (j|j) out <;> simp [sitesX] at out <;> simp [observed,pack,bitAt,fixedBit,out]

theorem recover {x : State} (h : holds x) :
    observed (x (.inl 10)) (!(x (.inr 8))) = x := by
  funext j
  by_cases e : j ∈ sitesX
  · simp [sitesX] at e
    rcases e with rfl|rfl <;> simp [observed,pack,bitAt]
  exact (holds_observed _ _ j e).trans (h j e).symm

theorem holds_sum (f : State → ℂ) :
    (∑ x ∈ univ.filter holds, f x) = ∑ l : Bool, ∑ r : Bool, f (observed l r) := by
  let g (a : Bool × Bool) := f (observed a.1 a.2)
  have k : ∑ a, g a = ∑ l : Bool, ∑ r : Bool, f (observed l r) := Fintype.sum_prod_type g
  rw [← k]
  symm
  refine sum_bij (fun (a : Bool × Bool) _ => observed a.1 a.2)
    (fun _ _ => mem_filter.mpr ⟨mem_univ _,holds_observed _ _⟩) ?_ ?_ (fun _ _ => rfl)
  · intro a _ b _ h
    exact Prod.ext (by simpa [observed,pack,bitAt] using congrFun h (.inl 10))
      (by simpa [observed,pack,bitAt] using congrFun h (.inr 8))
  · intro x hx
    exact ⟨(x (.inl 10),!(x (.inr 8))),mem_univ _,recover (mem_filter.mp hx).2⟩

theorem measured_entry (x y : State) :
    tens measured x y = if holds x then (if holds y then 1/4 else 0) else 0 := by
  unfold tens
  by_cases h : holds x ∧ holds y
  · rw [if_pos h.1,if_pos h.2,← prod_subset (subset_univ sitesX)]
    · rw [sitesX,prod_insert (by simp),prod_singleton]
      norm_num [sitesX,measured,positive_entry]
    · intro j _ out
      simp [measured,out,single,h.1 j out,h.2 j out]
  have k : ∃ j, j ∉ sitesX ∧ ¬(x j = fixedBit j ∧ y j = fixedBit j) := by
    by_contra! all
    exact h ⟨fun j ne => (all j ne).1,fun j ne => (all j ne).2⟩
  obtain ⟨j,out,bad⟩ := k
  have z : measured j (x j) (y j) = 0 := by rw [measured,if_neg out,single,if_neg bad]
  rw [prod_eq_zero (mem_univ j) z]
  split_ifs <;> tauto

theorem projector_read (u : ℂ) :
    read (ensemble u) (tens measured) = (plus_event u : ℂ) := by
  rw [ensemble,read_vector,form]
  have inner (x) : (∑ y, conj (psi u x) * psi u y * tens measured x y) =
      if holds x then (∑ y ∈ univ.filter holds, conj (psi u x) * psi u y * (1/4)) else 0 := by
    by_cases e : holds x
    · simp only [measured_entry,if_pos e,mul_ite,mul_zero,← sum_filter]
    simp [measured_entry,e]
  simp only [inner,← sum_filter,holds_sum]
  rw [plus_event,Complex.normSq_eq_conj_mul_self]
  simp only [map_div₀,map_ofNat,map_sum]
  simp only [Fintype.sum_bool]
  ring

theorem projector_joint (u : ℂ) :
    read (ensemble u) (tens measured) = (Complex.normSq (1-u) / (4 * 2^25 * (23/8)) : ℝ) := by
  rw [projector_read,spectator]

assert_kernel_only projector_read
assert_kernel_only projector_joint

def spectators (j : Position) :=
  if j ∈ sitesX then eye else single (fixedBit j) (fixedBit j)

theorem spectator_entry (x y : State) :
    tens spectators x y = if x = y then (if holds x then 1 else 0) else 0 := by
  by_cases eq : x = y
  · subst y
    rw [if_pos rfl]
    by_cases h : holds x
    · rw [if_pos h]
      refine prod_eq_one fun j _ => ?_
      by_cases t : j ∈ sitesX
      · simp [spectators,t,eye]
      simp [spectators,t,h j t,single]
    rw [if_neg h]
    unfold holds at h
    push Not at h
    obtain ⟨j,t,e⟩ := h
    exact prod_eq_zero (mem_univ j) (by simp [spectators,t,e,single])
  rw [if_neg eq]
  obtain ⟨j,h⟩ := Function.ne_iff.mp eq
  refine prod_eq_zero (mem_univ j) ?_
  by_cases t : j ∈ sitesX
  · simp [spectators,t,eye,h]
  rw [spectators,if_neg t,single,if_neg (fun e => h (e.1.trans e.2.symm))]

theorem spectator_mass (u : ℂ) :
    read (ensemble u) (tens spectators) = ((postMass u / denominator : ℝ) : ℂ) := by
  rw [ensemble,read_vector,form]
  have inner (x) : (∑ y, conj (psi u x) * psi u y * tens spectators x y) =
      if holds x then (Complex.normSq (psi u x) : ℂ) else 0 := by
    by_cases h : holds x <;> simp [spectator_entry,h,Complex.normSq_eq_conj_mul_self]
  simp only [inner,← sum_filter,holds_sum]
  simp only [observed_entry,map_mul,scalar_norm,← mul_sum,
    ← Complex.ofReal_sum,postMass,div_eq_inv_mul]

theorem conditional {u : ℂ} (hu : u * conj u = 1) :
    read (ensemble u) (tens measured) / read (ensemble u) (tens spectators) =
      (((1-u.re)/4 : ℝ) : ℂ) := by
  rw [projector_read,spectator_mass,(interference u hu).1,plus_coordinate u hu,← Complex.ofReal_div]
  congr 1
  norm_num [denominator]
  ring

assert_kernel_only spectator_mass
assert_kernel_only conditional

end
end TetraStereo.Clar.Circle
