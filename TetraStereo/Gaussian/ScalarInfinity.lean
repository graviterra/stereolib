import TetraStereo.Gaussian.ScalarErrors

/-!
# Graviterra — comparison with the vertical kernel in every arity

Only the finite slopes need pairwise separation. The kernel of the
input map is allowed to have arbitrary positive rank and its output
can be arbitrary. This permits a genuinely multivalued relation.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarTerms ScalarMeets
variable {V I J E : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} [Fintype I] [Fintype J] {P : Set (I → V)}
  {A : E → (I → V) →+ (J → V)} {B : (I → V) →+ (J → V)}
  (T : Ranks H) (R : Residual H P A B)

include T R in
theorem vertical_sum (s : Finset E) :
    ∃ W : Set (I → V), H.alg.has W ∧ W ⊆ P ∧
      (∀ b, b ∉ s → A b '' W = B '' W) ∧
      (∑ a ∈ s, (S.G.d (part (A a) P) - S.G.d (part B P))) ≤ S.G.d (B '' W) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨{0},bot_has H.alg,singleton_subset_iff.mpr (H.zero R.dom),?_,?_⟩
    · intro b _
      rw [zero_map,zero_map]
    rw [Finset.sum_empty,zero_map,T.empty]
  | @insert a s hna ih =>
    obtain ⟨W,hw,hwP,out,cost⟩ := ih
    let K := part (A a) P
    let L := plus W K
    have hk := part_has (R.eqns a) R.dom
    have hl : H.alg.has L := plus_has T hw hk
    have hlp : L ⊆ P := by
      rintro _ ⟨u,hu,v,hv,rfl⟩
      simpa only [zero_sub,sub_neg_eq_add] using
        H.diff R.dom (hwP hu) (H.diff R.dom (H.zero R.dom) hv.1)
    refine ⟨L,hl,hlp,?_,?_⟩
    · intro b hb
      rw [Finset.mem_insert,not_or] at hb
      unfold L K
      rw [plus_image,plus_image,out b hb.2,R.cross a b (Ne.symm hb.1)]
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
    have h₂ := nullity T R.head hl
    have h₃ := mono T (part_has R.head hl) (part_has R.head R.dom)
      (fun _ h => ⟨hlp h.1,h.2⟩)
    rw [Finset.sum_insert hna]
    unfold K at h₁
    linarith only [h₁,h₂,h₃,cost]

variable {D : Old V} {C : E → V →+ V} {q : ℕ → E}
  {U : ℕ → V →+ V} (M : Setup H D C q U)

include M

theorem Setup.vertical_le (hp : D.has P) (i o : J → I) :
    S.G.d (part (residual i o (U 0)) P) ≤ S.G.d (part (select i) P) := by
  classical
  by_contra! lt
  have pos := sub_pos.mpr lt
  obtain ⟨n,hn⟩ := exists_nat_gt
    ((Fintype.card J : ℝ) / (S.G.d (part (residual i o (U 0)) P) - S.G.d (part (select i) P)))
  have R := separated M.ranks M.full i o (M.old hp) (M.stable hp)
  obtain ⟨W,hw,_,_,c⟩ := vertical_sum M.ranks R ((Finset.range n).image Sum.inr)
  have h := c.trans (bound M.ranks (image_has R.head hw))
  have hi : Injective (@Sum.inr E ℕ) := Sum.inr_injective
  rw [Finset.sum_image hi.injOn] at h
  have eq (a : ℕ) : S.G.d (part (residual i o (U a)) P) =
      S.G.d (part (residual i o (U 0)) P) := by
    have e := M.response_rank (M.old hp) (M.fixed hp) i o id a
    have he (Z : Set (I → V)) : select id '' Z = Z := image_id _
    simpa only [response,he] using e
  simp only [Sum.elim_inr,eq,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  exact (not_lt_of_ge h) ((div_lt_iff₀ pos).mp hn)

#print axioms vertical_sum
#print axioms Setup.vertical_le

end Graviterra.ScalarTable
end
