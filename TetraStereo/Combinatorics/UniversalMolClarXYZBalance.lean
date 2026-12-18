import TetraStereo.Combinatorics.UniversalMolClarXYZSwap

/-! # Each quadrature carries exactly half of the common mass -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}
variable {y : Bits I}

theorem star (c : Chart E) (P Q : Drawing E) (z : Bits I) :
    conj (interference c P Q z) = interference c Q P z := by
  simp [interference,mul_comm]

theorem aligned {s t m : ℂ} (h : t = m * s) (k : conj t = -m * conj s) (n : m ≠ 0) :
    t.re = 0 ↔ s.im = 0 := by
  have p : t.re = 0 ↔ t + conj t = 0 := by
    rw [Complex.ext_iff]
    simp
  have q : s.im = 0 ↔ s - conj s = 0 := by
    rw [Complex.ext_iff]
    simp
  rw [p,q,k,h,neg_mul,←sub_eq_add_neg,←mul_sub,mul_eq_zero,or_iff_right n]

theorem Switch.permutes (w : Switch c (Q,P) y z) :
    |(interference c P Q y).re| = |(interference c P Q z).im| := by
  obtain ⟨m,n,h,k⟩ := w
  have r : ‖ordered (edge c y) (Q,P)‖ = ‖ordered (edge c z) (Q,P)‖ := by
    by_cases e : ordered (edge c z) (Q,P) = 0
    · rw [h,e,mul_zero]
    exact ordered_mod (by rw [h]; exact mul_ne_zero n e) e
  have f : size c P y * size c Q y = size c P z * size c Q z := by
    have t (v) : size c P v * size c Q v = ‖interference c P Q v‖ := by
      rw [interference,norm_mul,Complex.norm_conj];rfl
    rw [t,t];simp only [scale_link,norm_mul,r]
  have a : (interference c P Q y).re = 0 ↔ (interference c P Q z).im = 0 := by
    apply aligned _ _ n
    · rw [scale_link,scale_link,h,mul_left_comm]
    rw [star,star,scale_link,scale_link]
    change ordered (edge c y) (P,Q) = _ * ordered (edge c z) (P,Q) at k
    rw [k,mul_left_comm]
  by_cases e : (interference c P Q y).re = 0
  · rw [e,a.mp e]
  rw [←quad,←quad,(disjoint c P Q y).resolve_left e,
    (disjoint c P Q z).resolve_right (mt a.mpr e),abs_zero,add_zero,zero_add] at f
  exact f

theorem halves (c : Chart E) (n : P ≠ Q) :
    (∑ z, |(interference c P Q z).re|) = affinity c P Q / 2 ∧
    (∑ z, |(interference c P Q z).im|) = affinity c P Q / 2 := by
  obtain ⟨e,h⟩ := exchange_perm c n.symm
  have p : (∑ z, |(interference c P Q z).im|) = ∑ z, |(interference c P Q z).re| :=
    Fintype.sum_equiv e _ _ fun z => (h z).permutes.symm
  have q := sum_congr (show (univ : Finset (Bits I)) = univ from rfl) fun z _ => quad c P Q z
  rw [sum_add_distrib,←affinity] at q
  constructor <;> linarith

assert_kernel_only Switch.permutes
assert_kernel_only halves
end
end TetraStereo.Clar.XYZ
