import TetraStereo.Gaussian.HatArithmeticLocal

/-!
# Graviterra — ideals from ranked divisibility

For a truncated valuation attaining all values in the unit interval and
detecting divisibility, the ideals are exactly the weak and strict upper
cuts. The weak cuts are principal and the strict cuts never are. The
maximal ideal equals its square despite every element being nilpotent.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Valued

open Set

variable {R : Type} [CommRing R] (w : Valued R)

def closedCut (r : ℝ) (hr : r ≤ 1) : Ideal R where
  carrier := {x | r ≤ w.v x}
  zero_mem' := hr.trans_eq ((w.zero 0).mpr rfl).symm
  add_mem' {x y} hx hy := (le_min hx hy).trans (w.add x y)
  smul_mem' a x hx := le_trans hx (w.monotone (dvd_mul_left x a))

def openCut (r : ℝ) (hr : r < 1) : Ideal R where
  carrier := {x | r < w.v x}
  zero_mem' := hr.trans_eq ((w.zero 0).mpr rfl).symm
  add_mem' {x y} hx hy := lt_of_lt_of_le (lt_min hx hy) (w.add x y)
  smul_mem' a x hx := lt_of_lt_of_le hx (w.monotone (dvd_mul_left x a))

theorem annihilator (x y : R) : x*y = 0 ↔ 1 ≤ w.v x + w.v y := by
  rw [← w.zero,w.mul,min_eq_left_iff]

variable (detect : ∀ x y, w.v x ≤ w.v y → x ∣ y)
  (all : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → ∃ x, w.v x = r)

include detect

theorem upward (I : Ideal R) {x y : R} (hx : x ∈ I) (h : w.v x ≤ w.v y) : y ∈ I := by
  obtain ⟨z,rfl⟩ := detect x y h
  exact I.mul_mem_right z hx

theorem total (I J : Ideal R) : I ≤ J ∨ J ≤ I := by
  by_cases h : I ≤ J
  · exact Or.inl h
  obtain ⟨x,hx,hx'⟩ := Set.not_subset.mp (show ¬(I : Set R) ⊆ J from h)
  refine Or.inr fun y hy => w.upward detect I hx ?_
  exact le_of_not_ge fun he => hx' (w.upward detect J hy he)

theorem cut (I : Ideal R) :
    ∃ r : ℝ, 0 ≤ r ∧ ((∃ h : r ≤ 1, I = w.closedCut r h) ∨
      (∃ h : r < 1, I = w.openCut r h)) := by
  let A := w.v '' (I : Set R)
  let r := sInf A
  have ha : A.Nonempty := ⟨_,0,I.zero_mem,rfl⟩
  have hb : ∀ b ∈ A, 0 ≤ b := by rintro _ ⟨x,_,rfl⟩; exact (w.bounds x).1
  have hlo : ∀ x ∈ I, r ≤ w.v x := fun x hx => csInf_le ⟨0,hb⟩ ⟨x,hx,rfl⟩
  have hhi : ∀ x, r < w.v x → x ∈ I := by
    intro x hx
    by_contra h
    apply hx.not_ge
    apply le_csInf ha
    rintro _ ⟨y,hy,rfl⟩
    exact le_of_not_ge (fun he => h (w.upward detect I hy he))
  have hr : r ≤ 1 := (hlo 0 I.zero_mem).trans (w.bounds 0).2
  refine ⟨r,le_csInf ha hb,?_⟩
  by_cases h : ∃ x ∈ I, w.v x = r
  · obtain ⟨x,hx,hx'⟩ := h
    refine Or.inl ⟨hr,?_⟩
    ext y
    exact ⟨hlo y,fun hy => w.upward detect I hx (hx'.trans_le hy)⟩
  have ht (x : R) (hx : x ∈ I) : r < w.v x :=
    lt_of_le_of_ne (hlo x hx) fun he => h ⟨x,hx,he.symm⟩
  refine Or.inr ⟨(ht 0 I.zero_mem).trans_le (w.bounds 0).2,?_⟩
  ext y
  exact ⟨ht y,hhi y⟩

include all in
theorem closed_principal {r : ℝ} (hl : 0 ≤ r) (hr : r ≤ 1) :
    ∃ x : R, w.closedCut r hr = Ideal.span {x} := by
  obtain ⟨x,hx⟩ := all r hl hr
  refine ⟨x,?_⟩
  ext y
  rw [Ideal.mem_span_singleton]
  exact ⟨fun h => detect x y (hx.trans_le h), fun h => hx.symm.trans_le (w.monotone h)⟩

omit detect in
include all in
theorem open_nonprincipal {r : ℝ} (hl : 0 ≤ r) (hr : r < 1) (x : R) :
    w.openCut r hr ≠ Ideal.span {x} := by
  intro he
  have hm' : x ∈ w.openCut r hr := by rw [he]; exact Ideal.mem_span_singleton_self x
  have hx : r < w.v x := hm'
  have h₁ : r < (r + w.v x)/2 := by linarith
  have h₂ : (r + w.v x)/2 < w.v x := by linarith
  obtain ⟨y,hy⟩ := all _ (hl.trans h₁.le) (h₂.le.trans (w.bounds x).2)
  have hm : y ∈ w.openCut r hr := h₁.trans_eq hy.symm
  rw [he,Ideal.mem_span_singleton] at hm
  exact h₂.not_ge ((w.monotone hm).trans_eq hy)

include all in
theorem radical_idempotent [IsLocalRing R] :
    IsLocalRing.maximalIdeal R * IsLocalRing.maximalIdeal R = IsLocalRing.maximalIdeal R := by
  refine le_antisymm Ideal.mul_le_left ?_
  intro x hx
  have hp := (w.nonunit x).mp hx
  obtain ⟨y,hy⟩ := all (w.v x/2) (by linarith) (by linarith [(w.bounds x).2])
  obtain ⟨z,hz⟩ := detect y x (by linarith)
  have h : w.v x = min 1 (w.v y + w.v z) := (congrArg w.v hz).trans (w.mul y z)
  rw [hz]
  apply Ideal.mul_mem_mul
  · exact (w.nonunit y).mpr (by linarith)
  apply (w.nonunit z).mpr
  have hm := h.trans_le (min_le_right _ _)
  linarith

#print axioms annihilator
#print axioms total
#print axioms cut
#print axioms closed_principal
#print axioms open_nonprincipal
#print axioms radical_idempotent

end Graviterra.Hat.Arithmetic.Valued
