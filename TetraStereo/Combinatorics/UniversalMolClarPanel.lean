import TetraStereo.Combinatorics.UniversalMolClarSphere

/-! # Selecting one fewer than twice the dimension in labelled outcomes -/
namespace TetraStereo.Clar.Matching
open Finset Comparison Frame
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}

def Raw (A : Finset (Bits I)) (a b : Coeff E) :=
  ∀ z ∈ A, Complex.normSq (signal E a z) = Complex.normSq (signal E b z)

def Agrees (A : Finset (Bits I)) (a b : Coeff E) :=
  ∀ z ∈ A, probability (signal E a) z = probability (signal E b) z

structure Reads (r : Drawing E) (A : Finset (Bits I)) (T : Finset (Drawing E × Drawing E)) :
    Prop where
  size : A.card ≤ 2 * Fintype.card (Drawing E) - 1
  edges : T.card ≤ Fintype.card (Drawing E) - 1
  tree : Reaches T r univ
  root : ∃ z ∈ A, ∀ a : Coeff E, signal E a z = a r
  raw : ∀ a b, Raw A a b → Data T a b

theorem panel {B : Finset Point} {c : Chart E} (h : Hex.Solid c B) (r : Drawing E) :
    ∃ A T, Reads r A T := by
  obtain ⟨T,sz,f,t⟩ := Comparison.select r (fun _ _ => Hex.flip_symm) (Hex.connected h r)
  choose x hx using isolate_value c
  choose y hy using (fun e : T => Hex.pair_value (f e.val e.property))
  let A := univ.image x ∪ univ.image y
  refine ⟨A,T,?_,sz,t,⟨x r,mem_union_left _
    (mem_image_of_mem _ (mem_univ _)),hx r⟩,?_⟩
  · have pos : 0 < Fintype.card (Drawing E) := Fintype.card_pos_iff.mpr ⟨r⟩
    have bx : (univ.image x).card ≤ Fintype.card (Drawing E) := card_image_le.trans_eq card_univ
    have byy : (univ.image y).card ≤ T.card :=
      card_image_le.trans_eq (by simp)
    have u := card_union_le (univ.image x) (univ.image y)
    unfold A
    omega
  · intro a b e
    refine ⟨fun i => ?_,fun k hk => ?_⟩
    · rw [← hx i a,← hx i b]
      exact e _ (mem_union_left _ (mem_image_of_mem _ (mem_univ _)))
    · rw [← hy ⟨k,hk⟩ a,← hy ⟨k,hk⟩ b]
      exact e _ (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))

variable {r : Drawing E} {A : Finset (Bits I)} {T : Finset (Drawing E × Drawing E)}
  {a b : Coeff E}

/-- Dividing by a measured nonzero amplitude fixes the common
complex scale. The input vectors need not already have unit norm. -/
theorem Reads.anchor (p : Reads r A T) (n : a r ≠ 0) (h : Agrees A a b) :
    ∃ u : ℂ, u ≠ 0 ∧ u • b ∈ choices T r a ∧
      energy (signal E a) = energy (signal E (u • b)) := by
  obtain ⟨z,hz,f⟩ := p.root
  have pos := energy_pos (show signal E a z ≠ 0 by rwa [f])
  have e := h z hz
  rw [probability,probability,f,f] at e
  have pa := Complex.normSq_pos.mpr n
  have nb : b r ≠ 0 := by
    intro eq
    rw [eq,Complex.normSq_zero,zero_div] at e
    exact (div_pos pa pos).ne' e
  let u := a r / b r
  have un : u ≠ 0 := div_ne_zero n nb
  have root : (u • b) r = a r := div_mul_cancel₀ _ nb
  have same : Agrees A a (u • b) := by
    intro x hx
    rw [map_smul,rescale un]
    exact h x hx
  have posb := energy_pos (show signal E (u • b) z ≠ 0 by rwa [f,root])
  have m := same z hz
  rw [probability,probability,f,f,root,div_eq_div_iff pos.ne' posb.ne'] at m
  have eq := mul_left_cancel₀ pa.ne' m
  have raw : Raw A a (u • b) := by
    intro x hx
    have k := same x hx
    rw [probability,probability,eq] at k
    exact (div_left_inj' pos.ne').mp k
  exact ⟨u,un,⟨p.raw _ _ raw,root⟩,eq.symm⟩

assert_kernel_only panel
assert_kernel_only Reads.anchor
end
end TetraStereo.Clar.Matching
