import TetraStereo.Gaussian.ScalarVariation

/-!
# Graviterra — a single rank budget for an arbitrary chain of domains

At every distinct parameter one may choose a different domain, provided
the chosen domains are nested. The sum of their excess nullities is at
most the rank of the input map on any common upper domain. No ambient
field of operators or assumed generic element is needed.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarMeets ScalarTerms
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J] {P Q W : Set (I → V)}
  {A : E → (I → V) →+ (J → V)} {B : (I → V) →+ (J → V)}

def excess (S : Space V κ) (A : E → (I → V) →+ (J → V)) (P : Set (I → V)) (a : E) :=
  S.G.d (part (A a) P) - baseline S A P

variable (T : Ranks H) (R : Residual H P A B)

include T R in
lemma excess_nonneg (a : E) : 0 ≤ excess S A P a := by
  apply sub_nonneg.mpr
  apply ciInf_le _ a
  refine ⟨0,?_⟩
  rintro _ ⟨b,rfl⟩
  exact nonneg T (part_has (R.eqns b) R.dom)

include T R in
theorem step [DecidableEq E] {s : Finset E} {a : E} (hna : a ∉ s) (hw : H.alg.has W) (hwP : W ⊆ P)
    (out : ∀ b, b ∉ s → A b '' W = B '' W)
    (inc : ∀ b, A b '' W ⊆ B '' W) :
    ∃ L, H.alg.has L ∧ L ⊆ P ∧
      (∀ b, b ∉ insert a s → A b '' L = B '' L) ∧
      (∀ b, A b '' L ⊆ B '' L) ∧
      S.G.d (B '' W) + excess S A P a ≤ S.G.d (B '' L) := by
  classical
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
  unfold K at h₁
  haveI : Nonempty E := ⟨a⟩
  unfold excess
  rw [← add_sub_assoc,sub_le_comm]
  apply le_ciInf
  intro c
  have h₂ := nullity T (R.eqns c) hl
  have h₃ := mono T (part_has (R.eqns c) hl) (part_has (R.eqns c) R.dom)
    (fun _ h => ⟨hlp h.1,h.2⟩)
  have h₄ := mono T (image_has (R.eqns c) hl) (image_has R.head hl) (sub c)
  linarith only [h₁,h₂,h₃,h₄]
include T in
theorem nested_accumulate (domains : E → Set (I → V))
    (res : ∀ a, Residual H (domains a) A B) (s : Finset E)
    (chain : ∀ a ∈ s, ∀ b ∈ s, domains a ⊆ domains b ∨ domains b ⊆ domains a)
    (hq : H.alg.has Q) (hupper : ∀ a ∈ s, domains a ⊆ Q) :
    ∃ W : Set (I → V), H.alg.has W ∧ W ⊆ Q ∧
      (∀ b, b ∉ s → A b '' W = B '' W) ∧ (∀ b, A b '' W ⊆ B '' W) ∧
      (∑ a ∈ s, excess S A (domains a) a) ≤ S.G.d (B '' W) := by
  classical
  induction s using Finset.strongInductionOn generalizing Q with
  | _ s ih =>
    by_cases he : s.Nonempty
    · obtain ⟨a,ha,hm⟩ := Finset.exists_max_image s (fun a => S.G.d (domains a)) he
      have upper (b) (hb : b ∈ s.erase a) : domains b ⊆ domains a := by
        have h := Finset.mem_of_mem_erase hb
        rcases chain b h a ha with hba|hab
        · exact hba
        by_cases e : domains a = domains b
        · exact e.symm.subset
        exact ((T.strict (res a).dom (res b).dom hab e).not_ge (hm b h)).elim
      obtain ⟨W,hw,wp,out,inc,cost⟩ := ih (s.erase a) (Finset.erase_ssubset ha)
        (fun b hb c hc => chain b (Finset.mem_of_mem_erase hb) c (Finset.mem_of_mem_erase hc))
        (res a).dom upper
      obtain ⟨L,hl,lq,oth,less,add⟩ := step T (res a) (Finset.notMem_erase a s) hw wp out inc
      rw [Finset.insert_erase ha] at oth
      refine ⟨_,hl,lq.trans (hupper a ha),oth,less,?_⟩
      rw [← Finset.sum_erase_add _ _ ha]
      exact (add_le_add_left cost _).trans add
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    refine ⟨{0},bot_has H.alg,singleton_subset_iff.mpr (H.zero hq),
      fun _ _ => by rw [zero_map,zero_map],fun _ => by rw [zero_map,zero_map],?_⟩
    rw [Finset.sum_empty,zero_map,T.empty]
include T in
theorem nested_budget (domains : E → Set (I → V))
    (res : ∀ a, Residual H (domains a) A B) (s : Finset E)
    (chain : ∀ a ∈ s, ∀ b ∈ s, domains a ⊆ domains b ∨ domains b ⊆ domains a)
    (hq : H.alg.has Q) (hupper : ∀ a ∈ s, domains a ⊆ Q)
    (head : H.alg.has (plot B)) :
    (∑ a ∈ s, excess S A (domains a) a) ≤ S.G.d (B '' Q) := by
  obtain ⟨_,hw,hwq,_,_,cost⟩ := nested_accumulate T domains res s chain hq hupper
  exact cost.trans (mono T (image_has head hw) (image_has head hq) (image_mono hwq))

#print axioms step
#print axioms nested_accumulate
#print axioms nested_budget

end Graviterra.ScalarTable
end
