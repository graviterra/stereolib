import TetraStereo.Combinatorics.UniversalMolClarPhysicalExpansion

/-! # Individual four-site outcomes have the same absolute contrast

Once the full Z probabilities of singlets agree, all X/Z
marginals of order at most three agree too. On four sites only
the top Pauli moment remains in the difference of any two
probabilities. All sixteen outcomes therefore have equal gain.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [DecidableEq I] [Fintype I] {E : I → I → Prop} {r s : ℕ}
  {A : Ens (Bits I) r} {B : Ens (Bits I) s} {S : Finset (Sites I)}

theorem top_moment (ha : Support.Drawn E A) (hb : Support.Drawn E B) (same : SameZ A B)
    (k : S.card ≤ 4) (a z : Bits I) :
    (2:ℂ)^S.card * contrast A B (marginal S a z) =
      signs S z S * contrast A B (matrix (masked S a)) := by
  rw [contrast,mul_sub,read_expansion,read_expansion,←sum_sub_distrib,
    sum_eq_single_of_mem S (mem_univ _)]
  · rw [contrast,mul_sub]
  intro T _ n
  by_cases h : T ⊆ S
  · have t := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h,n⟩)
    have small : Quantum.weight (masked T a) ≤ 3 := by rw [masked_weight];omega
    rw [even_readings (Six.invariant_of_drawn ha) (Six.invariant_of_drawn hb) same small
      (.inr (masked_real _ _)),sub_self]
  rw [signs_zero z h,zero_mul,zero_mul,sub_self]

theorem three_same (ha : Support.Drawn E A) (hb : Support.Drawn E B) (same : SameZ A B)
    (k : S.card ≤ 3) (a z : Bits I) :
    read A (marginal S a z) = read B (marginal S a z) := by
  have small := (masked_weight S a).trans_le k
  have e := top_moment ha hb same (k.trans (by decide)) a z
  rw [contrast,contrast,even_readings (Six.invariant_of_drawn ha)
    (Six.invariant_of_drawn hb) same small (.inr (masked_real _ _)),sub_self,mul_zero] at e
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by simp))

theorem four_norm (ha : Support.Drawn E A) (hb : Support.Drawn E B) (same : SameZ A B)
    (k : S.card = 4) (a z : Bits I) :
    ‖contrast A B (marginal S a z)‖ = ‖contrast A B (matrix (masked S a))‖ / 16 := by
  have e := congrArg norm (top_moment ha hb same k.le a z)
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,k,signs_norm,one_mul] at e
  rw [←e]
  ring

theorem four_iff (ha : Support.Drawn E A) (hb : Support.Drawn E B) (same : SameZ A B)
    (k : S.card = 4) (a z : Bits I) :
    read A (marginal S a z) = read B (marginal S a z) ↔
      read A (matrix (masked S a)) = read B (matrix (masked S a)) := by
  rw [←sub_eq_zero,←norm_eq_zero]
  change ‖contrast A B (marginal S a z)‖ = 0 ↔ _
  rw [four_norm ha hb same k]
  simp [contrast,sub_eq_zero]

variable {i j u v : Sites I}

def quartet (i j u v : Sites I) := ({i,j,u,v} : Finset (Sites I))

omit [Fintype I] in
theorem quartet_size (h : i ≠ j) (p : outside i j u) (q : outside i j v) (m : u ≠ v) :
    (quartet i j u v).card = 4 := by
  simp [quartet,h,p.1.symm,p.2.symm,q.1.symm,q.2.symm,m]

omit [Fintype I] in
theorem quartet_word (i j u v : Sites I) :
    masked (quartet i j u v) (xmask i j) = pulse i j u v := by
  funext k
  by_cases p : k = i ∨ k = j
  · rcases p with p|p <;> subst k <;> simp [masked,quartet,xmask,pulse]
  simp only [not_or] at p
  simp [masked,quartet,xmask,pulse,p.1,p.2]

theorem Sharp.outcomes {d : ℝ} (k : Sharp A B i j d) (h : i ≠ j)
    (ha : Support.Drawn E A) (hb : Support.Drawn E B) (same : SameZ A B) :
    ∃ u v, (quartet i j u v).card = 4 ∧
      ∀ z, ‖contrast A B (marginal (quartet i j u v) (xmask i j) z)‖ = d/8 := by
  obtain ⟨u,v,p,q,n,_,t⟩ := k
  have c := quartet_size h p q n
  refine ⟨u,v,c,fun z => ?_⟩
  rw [four_norm ha hb same c,quartet_word,t]
  ring

assert_kernel_only top_moment
assert_kernel_only three_same
assert_kernel_only four_norm
assert_kernel_only four_iff
assert_kernel_only Sharp.outcomes
end
end TetraStereo.Clar.Physical
