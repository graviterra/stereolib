import TetraStereo.Gaussian.ScalarRows

/-!
# Graviterra — agreement with a single-valued relation

Include the point at infinity as a comparison map. Its residual is
the input itself. The entire baseline vanishes for a relation having
zero vertical kernel, even when its domain is a proper subspace.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Function Set ScalarMeets ScalarTerms Cardinal
variable {V E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {A : E → V →+ V} {P : Set (Bool → V)}

def first (V : Type) [AddCommGroup V] : (Bool → V) →+ (Unit → V) :=
  select (fun _ => false)

def slope (X : V →+ V) : (Bool → V) →+ (Unit → V) :=
  residual (fun _ => false) (fun _ => true) X

def verticalZero (P : Set (Bool → V)) : Prop :=
  ∀ u ∈ P, u false = 0 → u true = 0

lemma graph_vertical {X : V → V} (hx : H.alg.has (ScalarTerms.graph X)) :
    verticalZero (ScalarTerms.graph X) := by
  have h : X 0 = 0 := H.zero hx
  intro u hu h₀
  exact (show X (u false) = u true from hu).symm.trans ((congrArg X h₀).trans h)

lemma slope_agreement (P : Set (Bool → V)) (X : V →+ V) :
    part (slope X) P = P ∩ ScalarTerms.graph X := by
  ext u
  simp only [part,slope,res_zero,mem_inter_iff,ScalarTerms.graph,mem_setOf_eq]
  exact and_congr_right fun _ => ⟨fun h => (h ()).symm,fun h _ => h.symm⟩

lemma part_first (hp : H.alg.has P) (v : verticalZero P) :
    part (first V) P = {0} := by
  ext u
  constructor
  · intro hu
    have h₀ : u false = 0 := congrFun hu.2 ()
    exact funext fun b => by cases b; exact h₀; exact v u hu.1 h₀
  intro h
  rw [mem_singleton_iff] at h
  subst u
  exact ⟨H.zero hp,rfl⟩

def extended (A : E → V →+ V) : Option E → (Bool → V) →+ (Unit → V) :=
  fun a => a.elim (first V) (slope ∘ A)

variable (T : Ranks H) (F : Family H A)

include T F in
theorem extended_residual (hp : H.alg.has P) (st : Stable A P) (v : verticalZero P) :
    Residual H P (extended A) (first V) := by
  have r : Residual H P (slope ∘ A) (first V) :=
    separated T F (fun _ => false) (fun _ => true) hp st
  refine ⟨hp,?_,r.head,?_⟩
  · rintro (_|a)
    · exact r.head
    exact r.eqns a
  rintro (_|a) (_|b) h
  · exact (h rfl).elim
  · change slope (A b) '' part (first V) P = first V '' part (first V) P
    rw [part_first hp v,zero_map,zero_map]
  · rfl
  exact r.cross a b (fun e => h (congrArg some e))
include T F in
theorem sum_agreement (hp : H.alg.has P) (st : Stable A P) (v : verticalZero P)
    (s : Finset E) : (∑ a ∈ s, S.G.d (P ∩ ScalarTerms.graph (A a))) ≤ 1 := by
  classical
  have h := charge_sum T (extended_residual T F hp st v) (s.image some) none
  rw [Finset.sum_image (Option.some_injective E).injOn] at h
  change (∑ a ∈ s, (S.G.d (part (slope (A a)) P) - S.G.d (part (first V) P))) ≤
    (Fintype.card Unit : ℝ) at h
  simpa only [slope_agreement,part_first hp v,T.empty,sub_zero,Fintype.card_unit,
    Nat.cast_one] using h

include T in
theorem move_agreement {L : V ≃+ V} (hl : H.alg.has (ScalarTerms.graph L))
    (hp : H.alg.has P) (hs : ∀ u ∈ P, L ∘ u ∈ P)
    {X Y : V →+ V} (hx : H.alg.has (ScalarTerms.graph X))
    (e : ∀ x, L (X x) = Y (L x)) :
    S.G.d (P ∩ ScalarTerms.graph Y) = S.G.d (P ∩ ScalarTerms.graph X) := by
  have he : act L.toAddMonoidHom Bool '' (P ∩ ScalarTerms.graph X) =
      P ∩ ScalarTerms.graph Y := by
    apply Subset.antisymm
    · rintro _ ⟨u,⟨hu,he⟩,rfl⟩
      exact ⟨hs u hu,(e _).symm.trans (congrArg L he)⟩
    rintro w ⟨hw,hg⟩
    obtain ⟨u,hu,rfl⟩ := (stabilized T hl hp hs).symm.subset hw
    exact ⟨_,⟨hu,L.injective ((e _).trans hg)⟩,rfl⟩
  rw [← he]
  exact rank_act T hl (H.alg.cap hp hx)

include T F in
theorem no_agreement (hp : H.alg.has P) (st : Stable A P) (v : verticalZero P)
    (f : ℕ → E) (hf : Injective f) (a : E)
    (same : ∀ i, S.G.d (P ∩ ScalarTerms.graph (A (f i))) = S.G.d (P ∩ ScalarTerms.graph (A a))) :
    P ∩ ScalarTerms.graph (A a) = {0} := by
  classical
  by_contra ne
  have hh := T.strict (bot_has H.alg) (H.alg.cap hp (F.has a))
    (singleton_subset_iff.mpr ⟨H.zero hp,H.zero (F.has a)⟩) (Ne.symm ne)
  rw [T.empty] at hh
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / S.G.d (P ∩ ScalarTerms.graph (A a)))
  have bound := sum_agreement T F hp st v ((Finset.range n).image f)
  rw [Finset.sum_image hf.injOn] at bound
  simp only [same,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at bound
  exact (not_lt_of_ge bound) ((div_lt_iff₀ hh).mp hn)

#print axioms extended_residual
#print axioms sum_agreement
#print axioms move_agreement
#print axioms no_agreement

end Graviterra.ScalarTable
end
