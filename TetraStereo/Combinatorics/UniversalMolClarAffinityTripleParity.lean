import TetraStereo.Combinatorics.UniversalMolClarAffinityTripleReal

/-! # Exact real erasure of the local branch bit -/
namespace TetraStereo.Clar.Affinity.Triple
open Finset Cyclic
open scoped Classical ComplexConjugate
noncomputable section

def parity (b : Bool) (z : Site → Bool) := block (realCircuit.setting z) b z

theorem parity_L (p : Prefix) (r t) :
    term (realCircuit.setting (leaf p r t)) false (leaf p r t) =
      (p.L r (p.align r t) : ℂ) := by
  rw [term_links,Fin.prod_univ_three]
  change link (embed p.f) (embed p.e) * link (embed (p.align r t)) (embed p.x) *
    link (embed (p.finish r)) (embed p.g) = _
  rw [contraction,contraction,contraction,pair_comm p.f,pair_comm (p.align r t),
    pair_comm (p.finish r),Prefix.L,Prefix.left,Prefix.a,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem parity_R (p : Prefix) (r t) :
    term (realCircuit.setting (leaf p r t)) true (leaf p r t) =
      (p.R r (p.align r t) : ℂ) := by
  rw [term_links,Fin.prod_univ_three]
  change link (embed p.f) (embed p.x) * link (embed (p.align r t)) (embed p.g) *
    link (embed (p.finish r)) (embed p.e) = _
  rw [contraction,contraction,contraction,pair_comm p.f,pair_comm (p.align r t),
    pair_comm (p.finish r),Prefix.R,Prefix.right,Prefix.b,Complex.ofReal_mul,Complex.ofReal_mul]
  ring

theorem parity_real (b z) : conj (parity b z) = parity b z := by
  obtain ⟨p,r,t,rfl⟩ : ∃ p r t, leaf p r t = z := ⟨_,_,_,leaf_history z⟩
  cases b <;> simp only [parity,block,parity_L,parity_R,Bool.false_eq_true,↓reduceIte,
    map_mul,map_add,map_sub,scale_real,Complex.conj_ofReal]

theorem parity_prob (p : Prefix) (r t b) :
    Complex.normSq (parity b (leaf p r t)) =
      ((p.L r (p.align r t))^2 + (p.R r (p.align r t))^2)/16 := by
  cases b <;> simp only [parity,block,parity_L,parity_R,Bool.false_eq_true,↓reduceIte,
    Complex.normSq_mul,scale_norm,den,←Complex.ofReal_add,←Complex.ofReal_sub,
    Complex.normSq_ofReal] <;> linarith only [p.align_balance r t]

theorem parity_equal (z) : Complex.normSq (parity false z) = Complex.normSq (parity true z) := by
  obtain ⟨p,r,t,rfl⟩ : ∃ p r t, leaf p r t = z := ⟨_,_,_,leaf_history z⟩
  rw [parity_prob,parity_prob]

theorem parity_total (b) : ∑ z, Complex.normSq (parity b z) = 1 := by
  have e (p : Prefix) : (∑ r, ∑ t, Complex.normSq (parity b (leaf p r t))) = 1/16 := by
    simp only [parity_prob,←sum_div,p.align_sum,p.total p.finish_ortho]
  rw [layers]
  simp only [e,sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul]
  norm_num

assert_kernel_only parity_real
assert_kernel_only parity_equal
assert_kernel_only parity_total

end
end TetraStereo.Clar.Affinity.Triple
