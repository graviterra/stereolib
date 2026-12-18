import TetraStereo.Combinatorics.UniversalMolClarXYZQuadrature

/-! # Swapping the two layers forces a uniform permutation of the phase tests -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {y z : Bits I} {A : Pair E → ℂ} {ε : ℝ}
variable {d : Pair E}

def Switch (c : Chart E) (d : Pair E) (y z : Bits I) :=
  ∃ m ≠ 0, ordered (edge c y) d = m * ordered (edge c z) d ∧
    ordered (edge c y) d.swap = -m * ordered (edge c z) d.swap

theorem turn_swap (e : Equiv.Perm (Bits I)) (l : ∀ z, ∃ q ≠ 0, Oppose c S v b (e z) z q)
    (hd : d ∈ S) (he : d.swap ∈ S) (s : Bool) (a : Single s d v b) :
    ∀ z, Switch c d (e z) z := by
  intro z
  obtain ⟨m,n,o⟩ := l z
  cases s
  · exact ⟨m,n,o false _ hd a,o true _ he a⟩
  refine ⟨-m,neg_ne_zero.mpr n,o true _ hd a,?_⟩
  rw [neg_neg]
  exact o false _ he a

theorem exchange_perm (c : Chart E) {P Q : Drawing E} (n : P ≠ Q) :
    ∃ e : Equiv.Perm (Bits I), ∀ z, Switch c (P,Q) (e z) z := by
  let S : Finset (Pair E) := insert (P,Q) {(Q,P)}
  have hd : (P,Q) ∈ S := by simp [S]
  have he : (Q,P) ∈ S := by simp [S]
  have g : Covered c S := by
    intro v b _ _ k d h t
    obtain ⟨i,hi,j,hj,u⟩ := k
    simp only [S,mem_insert,mem_singleton] at h hi hj
    rcases h with rfl|rfl <;> have ⟨p,q⟩ := t <;>
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
      simp [combined,mult,Ne.symm p,Ne.symm q] at u
  obtain ⟨v,u,a,b,k⟩ := top c (S := S) (one_lt_card.mpr ⟨_,hd,_,he,by simp [n]⟩)
  have one : ∃ s, Single s (P,Q) v b := by
    by_cases p : P.val v = b
    · refine ⟨false,p,fun q => ?_⟩
      change Q.val v = b at q
      obtain ⟨i,hi,j,hj,t⟩ := k.varies
      simp only [S,mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> simp [combined,mult,p,q] at t
    exact ⟨true,by_contra fun e => g _ _ k.last k.high k.varies _ hd ⟨p,e⟩,p⟩
  obtain ⟨s,x⟩ := one
  obtain ⟨w,h⟩|⟨t,h⟩ := k.toRim.alternative g
  · exact ⟨_,turn_swap (flipAt (.inl a)) (h.opposite k.toRim g) hd he s x⟩
  exact ⟨_,turn_swap (flipBoth t a) (h.exchange k.toRim g) hd he s x⟩

assert_kernel_only exchange_perm
end
end TetraStereo.Clar.XYZ
