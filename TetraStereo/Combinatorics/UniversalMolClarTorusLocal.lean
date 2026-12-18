import TetraStereo.Combinatorics.UniversalMolClarTorusBasis

/-! # Exact support restriction on one patch

Singleton words isolate all drawings outside the chosen three. One
further zero word forces the Q and R coefficients to cancel.
-/
namespace TetraStereo.Clar.Torus
open Finset Equiv
open scoped Classical ComplexConjugate
noncomputable section
open Matching Bonds
abbrev PatchVector := Circle.State → ℂ
abbrev Drawing50 := Drawing Patch50.G.edge

def Restricted (f : PatchVector) :=
  ∀ x, localKet false x = 0 → localKet true x = 0 → f x = 0

def LocalCode (f : PatchVector) :=
  ∃ a b : ℂ, ∀ x, f x = a * localKet false x + b * localKet true x

theorem root_plus : root ≠ plus := by
  intro e
  have z : Circle.P 0 = Circle.Q 0 := congrArg (fun p : Drawing50 => p.val 0) e
  revert z
  decide +kernel

theorem root_minus : root ≠ minus := by
  intro e
  have z : Circle.P 0 = Circle.R 0 := congrArg (fun p : Drawing50 => p.val 0) e
  revert z
  decide +kernel

theorem plus_minus : plus ≠ minus := by
  intro e
  have z : Circle.Q 8 = Circle.R 8 := congrArg (fun p : Drawing50 => p.val 8) e
  revert z
  decide +kernel

theorem zero_away (f : PatchVector) (h : Restricted f) (x : Circle.State)
    (u : Bonds.bond root.val x = 0) (v : Bonds.bond plus.val x = Bonds.bond minus.val x) : f x = 0 :=
  h x u (by change unitV * (Bonds.bond plus.val x - Bonds.bond minus.val x) = 0;rw [v,sub_self,mul_zero])

theorem physical_isolation (P : Drawing50) :
    ∃ x, ∀ Q : Drawing50, Bonds.bond Q.val x ≠ 0 ↔ Q = P := by
  obtain ⟨z,t⟩ := isolated Patch50.chart P
  refine ⟨flipped z,fun Q => ?_⟩
  have w : signed (flipped z) ≠ 0 := mt Complex.normSq_eq_zero.mpr (by rw [sign_sq];norm_num)
  rw [encoded,Support.flipped_twice,t]
  by_cases e : Q = P
  · rw [if_pos e,mul_one]
    exact iff_of_true (mul_ne_zero (pow_ne_zero _ Quantum.Dimer.d_ne) w) e
  · simp [e]

section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

theorem one_term (a : Coeff E) {P : Drawing E} {x : Bits I}
    (e : ∀ Q : Drawing E, Q ≠ P → Bonds.bond Q.val x = 0) :
    Support.synthesize a x = a P * Bonds.bond P.val x := by
  rw [Support.synthesize,sum_eq_single_of_mem P (mem_univ _)]
  exact fun Q _ n => by rw [e Q n,mul_zero]

theorem three_terms (a : Coeff E) {P Q R : Drawing E} (d : P ≠ Q) (e : P ≠ R)
    (t : Q ≠ R) (m : ∀ U : Drawing E, P ≠ U → Q ≠ U → R ≠ U → a U = 0) (x : Bits I) :
    Support.synthesize a x = a P * Bonds.bond P.val x +
      (a Q * Bonds.bond Q.val x + a R * Bonds.bond R.val x) := by
  rw [Support.synthesize,← sum_subset (subset_univ ({P,Q,R} : Finset (Drawing E)))]
  · simp [d,e,t]
  intro U _ n
  simp only [mem_insert,mem_singleton,not_or] at n
  rw [m U (Ne.symm n.1) (Ne.symm n.2.1) (Ne.symm n.2.2),zero_mul]

end

theorem outsider (a : Coeff Patch50.G.edge) (h : Restricted (Support.synthesize a))
    (P : Drawing50) (l : root ≠ P) (u : plus ≠ P) (v : minus ≠ P) : a P = 0 := by
  obtain ⟨x,t⟩ := physical_isolation P
  have off (Q : Drawing50) (n : Q ≠ P) : Bonds.bond Q.val x = 0 := by
    by_contra e
    exact n ((t Q).mp e)
  have m := zero_away _ h x (off _ l) ((off _ u).trans (off _ v).symm)
  rw [one_term a off] at m
  exact (mul_eq_zero.mp m).resolve_right ((t P).mpr rfl)

theorem restrict_three (a : Coeff Patch50.G.edge) (h : Restricted (Support.synthesize a))
    (x : Circle.State) :
    Support.synthesize a x = a root * Bonds.bond root.val x +
      (a plus * Bonds.bond plus.val x + a minus * Bonds.bond minus.val x) := by
  exact three_terms a root_plus root_minus plus_minus (outsider a h) x

def noiseWord : Circle.State :=
  Sum.elim (fun i => decide (i = 1)) (fun i => decide (i = 0))

theorem test_word (P : Drawing50) (e : P.val 0 = 1) : fits P.val noiseWord := by
  intro i
  change decide (P.val i = 1) = decide (i = 0)
  simp [← e,P.val.injective.eq_iff]

theorem root_off : ¬ fits root.val noiseWord := by
  intro p
  exact Bool.noConfusion (p 0)

theorem witness :
    ∃ x, Bonds.bond root.val x = 0 ∧ Bonds.bond plus.val x = Bonds.bond minus.val x ∧
      Bonds.bond plus.val x ≠ 0 := by
  have p := test_word plus rfl
  have q := test_word minus rfl
  have n : signed (flipped noiseWord) ≠ 0 :=
    mt Complex.normSq_eq_zero.mpr (by rw [sign_sq];norm_num)
  refine ⟨flipped noiseWord,?_,?_,?_⟩
  · rw [encoded,Support.flipped_twice,if_neg root_off,mul_zero]
  · rw [encoded,encoded,Support.flipped_twice,if_pos p,if_pos q]
  · rw [encoded,Support.flipped_twice,if_pos p,mul_one]
    exact mul_ne_zero (pow_ne_zero _ Quantum.Dimer.d_ne) n

theorem cancellation (a : Coeff Patch50.G.edge) (h : Restricted (Support.synthesize a)) :
    a minus = -a plus := by
  obtain ⟨x,u,v,w⟩ := witness
  have m := zero_away _ h x u v
  rw [restrict_three a h,u,mul_zero,zero_add,← v,← add_mul] at m
  exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp m).resolve_right w)

theorem local_code {f : PatchVector} (p : f ∈ Support.span (Support.graph Patch50.G.edge) univ)
    (h : Restricted f) : LocalCode f := by
  obtain ⟨a,rfl⟩ := Support.physical_iff.mp p
  refine ⟨a root,a plus / unitV,fun x => ?_⟩
  rw [restrict_three a h,cancellation a h]
  change _ = a root * Bonds.bond root.val x +
    a plus / unitV * (unitV * (Bonds.bond plus.val x - Bonds.bond minus.val x))
  rw [← mul_assoc (a plus / unitV),div_mul_cancel₀ _ unitV_ne]
  ring

assert_kernel_only physical_isolation
assert_kernel_only cancellation
assert_kernel_only local_code
end
end TetraStereo.Clar.Torus
