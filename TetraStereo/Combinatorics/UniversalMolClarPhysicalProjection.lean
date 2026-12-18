import TetraStereo.Combinatorics.UniversalMolClarPhysicalMagnet

/-! # Exact product contrast on two retained sites -/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product
open scoped Classical ComplexConjugate
noncomputable section

theorem two_term {H : Type*} {v w : H → ℂ}
    (e : ∀ x, conj (v x)*v x = conj (w x)*w x) (x y : H)
    {a b : ℂ} (ha : conj a = a) (hb : conj b = b) :
    conj (a*v x + b*v y)*(a*v x + b*v y) -
      conj (a*w x + b*w y)*(a*w x + b*w y) = a*b*coherence v w x y := by
  simp only [coherence,map_add,map_mul,ha,hb]
  linear_combination a^2 * e x + b^2 * e y

theorem one_term {a b : ℂ} (e : conj a*a = conj b*b) (t : ℂ) :
    conj (t*a)*(t*a) - conj (t*b)*(t*b) = 0 := by
  rw [map_mul,map_mul]
  linear_combination conj t*t * e

variable {I : Type*} [Fintype I] [DecidableEq I] {i j : Sites I}
  {v w : Bits I → ℂ} {a b : Bra}

def pairGap (v w : Bits I → ℂ) (i j : Sites I) (z : Bits I) (a b : Bra) :=
  read (vector v) (effect (pairBra i j z a b)) - read (vector w) (effect (pairBra i j z a b))

theorem pair_gap (h : i ≠ j) (z : Bits I) (ha : RealVec a) (hb : RealVec b)
    (bv : Balanced v) (bw : Balanced w) (same : SameZ (vector v) (vector w)) :
    pairGap v w i j z a b = a false*a true * (b false*b true) *
      coherence v w (put i j z false true) (put i j z true false) := by
  have e (x : Bits I) : conj (v x)*v x = conj (w x)*w x := by
    rw [←Complex.normSq_eq_conj_mul_self,←Complex.normSq_eq_conj_mul_self,
      Support.labelled_z.mp same x]
  rw [pairGap,vector_effect,vector_effect,four_terms h,four_terms h]
  rcases sections h z with s|s|s
  · obtain ⟨p,q⟩ := s v bv
    obtain ⟨r,t⟩ := s w bw
    have f : conj (a false*b true) = a false*b true := by rw [map_mul,ha,hb]
    have g : conj (a true*b false) = a true*b false := by rw [map_mul,ha,hb]
    simp only [p,q,r,t,mul_zero,zero_add,add_zero]
    rw [two_term e _ _ f g]
    ring
  · obtain ⟨p,q,r⟩ := s v bv
    obtain ⟨u,t,k⟩ := s w bw
    simp only [p,q,r,u,t,k,coherence,mul_zero,zero_add,add_zero,sub_zero]
    exact one_term (e _) _
  · obtain ⟨p,q,r⟩ := s v bv
    obtain ⟨u,t,k⟩ := s w bw
    simp only [p,q,r,u,t,k,coherence,mul_zero,add_zero,sub_zero]
    exact one_term (e _) _

variable {E : I → I → Prop} {P Q R S : Matching.Drawing E}

theorem collision.pair_gap (f : collision P Q R S) (h : i ≠ j) (z : Bits I)
    (ha : RealVec a) (hb : RealVec b) :
    pairGap (state P Q R S) (state R S P Q) i j z a b =
      a false*a true * (b false*b true) *
      coherence (state P Q R S) (state R S P Q) (put i j z false true) (put i j z true false) :=
  Physical.pair_gap h z ha hb (balanced (drawn_state P Q R S)) (balanced (drawn_state R S P Q)) f.same

assert_kernel_only pair_gap
assert_kernel_only collision.pair_gap
end
end TetraStereo.Clar.Physical
