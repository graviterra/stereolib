import TetraStereo.Gaussian.ScalarArithmetic

/-!
# Graviterra — specialization of commuting operators without a field extension

Let P be a labeled domain and let K a be the kernel there of the residual
equation at a. On K a, the other residuals each have the same image as the
input map J. We prove the total variation bound for these kernel ranks.
Neither existence of a generic point nor a field of endomorphisms is needed.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J]
  {P : Set (I → V)} {A : E → (I → V) →+ (J → V)} {B : (I → V) →+ (J → V)}

structure Residual (H : Ambient S) (P : Set (I → V))
    (A : E → (I → V) →+ (J → V)) (B : (I → V) →+ (J → V)) : Prop where
  dom : H.alg.has P
  eqns : ∀ a, H.alg.has (plot (A a))
  head : H.alg.has (plot B)
  cross : ∀ a b, a ≠ b → A b '' part (A a) P = B '' part (A a) P

variable (T : Ranks H) (R : Residual H P A B)

omit [Fintype I] [Fintype J] in
lemma zero_map (L : (I → V) →+ (J → V)) : L '' ({0} : Set (I → V)) = {0} := by
  simp

omit [Fintype I] [Fintype J] in
lemma part_image (L : (I → V) →+ (J → V)) (P : Set (I → V)) :
    L '' part L P ⊆ {0} := by
  rintro _ ⟨_,h,rfl⟩
  exact h.2

omit [Fintype J] in
include R in
lemma residual_le (a b : E) : A b '' part (A a) P ⊆ B '' part (A a) P := by
  by_cases he : a = b
  · subst b
    apply (part_image _ P).trans
    exact singleton_subset_iff.mpr ⟨0,⟨H.zero R.dom,(A a).map_zero⟩,B.map_zero⟩
  exact (R.cross a b he).subset

include T R

/-- Build the sum of the kernels successively. Each new exceptional
kernel is charged only to the increase in rank of the input image. -/
theorem accumulate (s : Finset E) (c : E) :
    ∃ W : Set (I → V), H.alg.has W ∧ W ⊆ P ∧
      (∀ b, b ∉ s → A b '' W = B '' W) ∧
      (∀ b, A b '' W ⊆ B '' W) ∧
      (∑ a ∈ s, (S.G.d (part (A a) P) - S.G.d (part (A c) P))) ≤ S.G.d (B '' W) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0},bot_has H.alg,singleton_subset_iff.mpr (H.zero R.dom),
      fun _ _ => by rw [zero_map,zero_map],fun _ => by rw [zero_map,zero_map],?_⟩
    rw [Finset.sum_empty,zero_map,T.empty]
  | @insert a s hna ih =>
    obtain ⟨W,hw,hwP,out,inc,cost⟩ := ih
    let K := part (A a) P
    let L := plus W K
    have hk := part_has (R.eqns a) R.dom
    have hl : H.alg.has L := plus_has T hw hk
    have hlp : L ⊆ P := by
      rintro _ ⟨u,hu,v,hv,rfl⟩
      simpa only [zero_sub,sub_neg_eq_add] using
        H.diff R.dom (hwP hu) (H.diff R.dom (H.zero R.dom) hv.1)
    have sub (b) : A b '' L ⊆ B '' L := by
      unfold L
      rw [plus_image,plus_image]
      exact plus_mono (inc b) (residual_le R a b)
    refine ⟨L,hl,hlp,?_,sub,?_⟩
    · intro b hb
      rw [Finset.mem_insert,not_or] at hb
      unfold L K
      rw [plus_image, plus_image, out b hb.2, R.cross a b (Ne.symm hb.1)]
    have ker : part (A a) L = K := by
      refine Subset.antisymm (fun _ h => ⟨hlp h.1,h.2⟩) ?_
      intro v hv
      exact ⟨⟨0,H.zero hw,v,hv,zero_add _⟩,hv.2⟩
    have img : A a '' L = B '' W := by
      rw [← out a hna]
      apply Subset.antisymm
      · rintro _ ⟨_,⟨u,hu,v,hv,rfl⟩,rfl⟩
        exact ⟨u,hu,by rw [map_add,hv.2,add_zero]⟩
      rintro _ ⟨u,hu,rfl⟩
      exact ⟨u,⟨u,hu,0,H.zero hk,add_zero _⟩,rfl⟩
    have h₁ := nullity T (R.eqns a) hl
    rw [ker,img] at h₁
    have h₂ := nullity T (R.eqns c) hl
    have h₃ := mono T (part_has (R.eqns c) hl) (part_has (R.eqns c) R.dom)
      (fun _ h => ⟨hlp h.1,h.2⟩)
    have h₄ := mono T (image_has (R.eqns c) hl) (image_has R.head hl) (sub c)
    rw [Finset.sum_insert hna]
    unfold K at h₁
    linarith only [h₁,h₂,h₃,h₄,cost]

theorem charge_sum (s : Finset E) (c : E) :
    (∑ a ∈ s, (S.G.d (part (A a) P) - S.G.d (part (A c) P))) ≤
      (Fintype.card J : ℝ) := by
  obtain ⟨W,hw,_,_,_,cost⟩ := accumulate T R s c
  exact cost.trans (bound T (image_has R.head hw))

omit T R in
def baseline (S : Space V κ) (A : E → (I → V) →+ (J → V)) (P : Set (I → V)) :=
  ⨅ a, S.G.d (part (A a) P)

theorem variation [Nonempty E] (s : Finset E) :
    (∑ a ∈ s, |S.G.d (part (A a) P) - baseline S A P|) ≤ (Fintype.card J : ℝ) := by
  have hl : BddBelow (range fun a => S.G.d (part (A a) P)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨a,rfl⟩
    exact nonneg T (part_has (R.eqns a) R.dom)
  have ge (a : E) : baseline S A P ≤ S.G.d (part (A a) P) :=
    ciInf_le hl a
  simp only [abs_of_nonneg (sub_nonneg.mpr (ge _)), Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul]
  by_cases he : s.Nonempty
  · have pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr he)
    rw [sub_le_comm,← div_le_iff₀' pos]
    apply le_ciInf
    intro c
    rw [div_le_iff₀' pos, sub_le_comm]
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] using charge_sum T R s c
  simp [Finset.not_nonempty_iff_eq_empty.mp he]

#print axioms accumulate
#print axioms charge_sum
#print axioms variation

end Graviterra.ScalarTable
end
