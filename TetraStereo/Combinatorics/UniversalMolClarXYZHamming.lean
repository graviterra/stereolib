import TetraStereo.Combinatorics.UniversalMolClarXYZAffinity

/-! # The varying north-edge bits encode the drawings injectively -/
namespace TetraStereo.Clar.XYZ
open Finset Four Matching Hex
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {c : Chart E} {P Q : Drawing E}
  {i j : I} {T : Finset I} {z : Bits I}

theorem different (h : i ∈ poles c P) (n : i ∉ poles c Q) : i ∈ live c univ := by
  refine mem_filter.mpr ⟨mem_univ _,_,pole.mp h,
    diff (d := (P,P)) (e := (Q,Q)) (s := false) (mem_univ _) (mem_univ _) rfl ?_⟩
  change Q.val i ≠ P.val i
  exact fun eq => n (pole.mpr (by rw [eq,pole.mp h]))

theorem distance_bound (c : Chart E) (P Q : Drawing E) : distance c P Q ≤ (live c univ).card := by
  apply card_le_card
  intro v h
  obtain ⟨w,n⟩ := mem_sdiff.mp h
  rcases mem_union.mp w with p|q
  · exact different p (fun e => n (mem_inter.mpr ⟨p,e⟩))
  exact different q (fun e => n (mem_inter.mpr ⟨e,q⟩))

theorem poles_inj (c : Chart E) : Function.Injective (poles c) := by
  intro P Q eq
  by_contra h
  have big : 1 < (insert (P,P) {(Q,Q)} : Finset (Pair E)).card :=
    one_lt_card.mpr ⟨(P,P),by simp,(Q,Q),by simp,by simp [h]⟩
  obtain ⟨v,u,a,b,k⟩ := top c big
  have q : P.val v = b ↔ Q.val v = b := by
    have l (R : Drawing E) : R.val v = b ↔ v ∈ poles c R := by
      rw [pole,←k.high];exact c.li.eq_iff.symm
    rw [l,l,eq]
  obtain ⟨d,hd,e,he,n⟩ := k.varies
  have l : b = P.val v ↔ b = Q.val v := by rw [eq_comm,q,eq_comm]
  simp only [mem_insert,mem_singleton] at hd he
  rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;> simp [combined,mult,l] at n

theorem count (c : Chart E) : Fintype.card (Drawing E) ≤ 2 ^ (live c univ).card := by
  let f := fun P => poles c P ∩ live c univ
  have inj : Function.Injective f := by
    intro P Q e
    apply poles_inj c
    have l (R U : Drawing E) (k : f R = f U) : poles c R ⊆ poles c U := by
      intro x p
      by_contra n
      have r : x ∈ f R := mem_inter.mpr ⟨p,different p n⟩
      exact n (mem_inter.mp (show x ∈ f U from k ▸ r)).1
    exact Subset.antisymm (l P Q e) (l Q P e.symm)
  rw [←card_powerset,←card_univ,←card_image_of_injective _ inj]
  exact card_le_card (image_subset_iff.mpr fun _ _ => mem_powerset.mpr inter_subset_right)

assert_kernel_only poles_inj
assert_kernel_only count
end
end TetraStereo.Clar.XYZ
