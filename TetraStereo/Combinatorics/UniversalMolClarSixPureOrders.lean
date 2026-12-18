import TetraStereo.Combinatorics.UniversalMolClarSixPureProjection

/-! # Local orders for a finite list of pure contenders

With the complete one-axis table, even one particular three-site
moment makes every pure fiber finite. Through two sites all
Pauli information leaves the circle. For real Pauli words the
corresponding sharp order is four.
-/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Quantum Inertia Support
open scoped Classical ComplexConjugate
noncomputable section

def remaining (W : Set Pauli) (v : State → ℂ) :=
  {D ∈ rays v | ∀ p ∈ W, query p D = query p (gram (vector v))}

def Lists (W : Set Pauli) := ∀ v, Drawn G.edge (vector v) → (remaining W v).Finite

theorem lists_iff (W : Set Pauli) : Lists W ↔ ∃ p ∈ W, cuts (query p) := by
  constructor
  · intro ok
    by_contra! n
    apply infinite (v := state 1 1) ⟨1,1,one_ne_zero,one_ne_zero,rfl⟩
    apply (ok _ (state_drawn 1 1)).subset
    intro D h
    refine ⟨h,fun p m => ?_⟩
    rw [exceptional_rays] at h
    obtain ⟨z,_,rfl⟩ := h
    have a : realSlope (query p) = 0 := by_contra fun t => n _ m (.inl t)
    have b : imagSlope (query p) = 0 := by_contra fun t => n _ m (.inr t)
    rw [state_gram,response_iff,a,b]
    simp
  rintro ⟨p,m,c⟩ v h
  exact (cuts_iff.mpr c v h).subset (fun _ e => ⟨e.1,e.2 p m⟩)

theorem finite_order (t : ℕ) : Lists {p | weight p ≤ t} ↔ 3 ≤ t := by
  rw [lists_iff]
  constructor
  · rintro ⟨p,m,h⟩
    by_contra n
    have l : weight p ≤ t := m
    exact h.elim (fun g => g (re_low (by omega))) (fun g => g (im_low (by omega)))
  intro k
  refine ⟨Circle.test false,Circle.test_weight.1.trans_le k,.inr ?_⟩
  change imagSlope (test false) ≠ 0
  norm_num [(test_slopes false).2.2.2]

theorem finite_real_order (t : ℕ) :
    Lists {p | weight p ≤ t ∧ RealWord p} ↔ 4 ≤ t := by
  rw [lists_iff]
  constructor
  · rintro ⟨p,⟨m,s⟩,h⟩
    by_contra n
    exact h.elim (fun g => g (re_low (by omega))) (fun g => g (im_real s))
  intro k
  refine ⟨Circle.test true,⟨Circle.test_weight.2.trans_le k,Circle.real_word⟩,.inl ?_⟩
  exact (uniform_iff.mp calibrated_uniform).1

theorem real_query {p : Pauli} (h : RealWord p) :
    Uniform (query p) ↔ Circle.moment 1 p ≠ Circle.moment (-1) p := by
  rw [uniform_iff,and_iff_left (im_real h),Circle.moment,Circle.moment,Ne,Ne,←query_iff,
    response_circle,response_circle]
  simp only [map_one,Complex.normSq_neg,Complex.one_re,Complex.one_im,Complex.neg_re,
    Complex.neg_im]
  constructor
  · intro n e
    exact n (by linarith)
  intro n e
  exact n (by rw [e];ring)

assert_kernel_only lists_iff
assert_kernel_only finite_order
assert_kernel_only finite_real_order
assert_kernel_only real_query
end
end TetraStereo.Clar.Patch50.Rigidity
