import TetraStereo.Gaussian.ScalarMixKernel

/-!
# Graviterra — rank splitting for three sets of copies

We use disjoint masks for the first two components. Their common
complement supplies the third component. Projected kernel ranks then
mix with weights exactly equal to the fractions of copies.
-/

noncomputable section
namespace Graviterra.Gaussian.Cycle

open Set Function Hat Shear ScalarTerms ScalarTable ScalarChain ScalarIteration
variable {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
  {u : Ultrafilter ℕ} {hu : (u : Filter ℕ) ≤ Filter.atTop}
  {s t : Finset I} {J K : Type} [Fintype J] [Fintype K]
  {P : Set (J → V I u hu)}

theorem mask_cap (s t : Finset I) (v : V I u hu) :
    mask u hu s (mask u hu t v) = mask u hu (s ∩ t) v := by
  obtain ⟨f,rfl⟩ := onto _ v
  rw [mask_raw,mask_raw,mask_raw]
  apply congrArg
  funext m w i
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [a,b]

theorem mask_comm (s t : Finset I) (v : V I u hu) :
    mask u hu s (mask u hu t v) = mask u hu t (mask u hu s v) := by
  rw [mask_cap,mask_cap,Finset.inter_comm]

theorem mask_zero (dis : Disjoint s t) (v : V I u hu) :
    mask u hu s (mask u hu t v) = 0 := by
  rw [mask_cap,Finset.disjoint_iff_inter_eq_empty.mp dis,empty]

theorem mask_join (dis : Disjoint s t) (v : V I u hu) :
    mask u hu (s ∪ t) v = mask u hu s v + mask u hu t v := by
  obtain ⟨f,rfl⟩ := onto _ v
  rw [mask_raw,mask_raw,mask_raw,← map_add]
  apply congrArg
  funext m w i
  by_cases a : i ∈ s
  · simp [a,Finset.disjoint_left.mp dis a]
  simp [a]

omit [Fintype J] in
theorem piece_cap (P : Set (J → V I u hu)) (s t : Finset I) :
    piece (piece P t) s = piece P (s ∩ t) := by
  unfold piece
  rw [image_image]
  exact congrArg (fun f => f '' P) (funext fun _ => funext fun _ => mask_cap _ _ _)

theorem mask_three (hp : (ambient (model I u hu)).alg.has P)
    (h : ∀ r : Finset I, ∀ v ∈ P, mask u hu r ∘ v ∈ P) (dis : Disjoint s t) :
    rank P = rank (piece P s) + rank (piece P t) + rank (piece P (s ∪ t)ᶜ) := by
  have e : t ∩ sᶜ = t := by
    ext i
    by_cases a : i ∈ t
    · simp [a,Finset.disjoint_left.mp dis.symm a]
    simp [a]
  have f : tᶜ ∩ sᶜ = (s ∪ t)ᶜ := by ext i; simp [and_comm]
  have k : ∀ v ∈ piece P sᶜ, mask u hu tᶜ ∘ v ∈ piece P sᶜ := by
    rintro _ ⟨v,hv,rfl⟩
    exact ⟨_,h _ v hv,funext fun _ => mask_comm _ _ _⟩
  have q := image_has (act_has (mask_graph u hu sᶜ)) hp
  rw [masked_sum s hp (h _),masked_sum (P := piece P sᶜ) t q k,piece_cap,piece_cap,e,f,add_assoc]

variable {X A B C : V I u hu →+ V I u hu} (i o : K → J)
  (hp : (ambient (model I u hu)).alg.has P) (stable : StableCopies P)
  (hx : (ambient (model I u hu)).alg.has (ScalarTerms.graph X))
  (ha : (ambient (model I u hu)).alg.has (ScalarTerms.graph A))
  (hb : (ambient (model I u hu)).alg.has (ScalarTerms.graph B))
  (hc : (ambient (model I u hu)).alg.has (ScalarTerms.graph C))
  (left : SplitsAt s X A) (middle : SplitsAt t X B)
  (right : SplitsAt (s ∪ t)ᶜ X C)

theorem remaining (dis : Disjoint s t) :
    fraction (s ∪ t)ᶜ = 1 - fraction s - fraction t := by
  rw [fraction_compl,fraction,fraction,fraction,Finset.card_union_of_disjoint dis,
    Nat.cast_add,add_div,sub_add_eq_sub_sub]

include hp stable hx ha hb hc left middle right
theorem rank_three (dis : Disjoint s t)
    (eq : ∀ (r : Finset I) v, X (mask u hu r v) = mask u hu r (X v)) :
    rank (part (residual i o X) P) =
      fraction s * rank (part (residual i o A) P) +
      fraction t * rank (part (residual i o B) P) +
      (1-fraction s-fraction t) * rank (part (residual i o C) P) := by
  have h (r : Finset I) : ∀ v ∈ part (residual i o X) P,
      mask u hu r ∘ v ∈ part (residual i o X) P :=
    fun _ hv => move_kernel i o (A := mask u hu r) (stable _) (eq r) hv
  rw [mask_three (part_has (graph_residual i o hx) hp) h dis,
    coincide i o stable left,coincide i o stable middle,coincide i o stable right,
    masked_rank s (part_has (graph_residual i o ha) hp) (uniform_kernel i o stable left.unif),
    masked_rank t (part_has (graph_residual i o hb) hp) (uniform_kernel i o stable middle.unif),
    masked_rank _ (part_has (graph_residual i o hc) hp) (uniform_kernel i o stable right.unif),
    remaining dis]

#print axioms mask_cap
#print axioms mask_zero
#print axioms mask_join
#print axioms piece_cap
#print axioms mask_three
#print axioms rank_three

end Graviterra.Gaussian.Cycle
end
