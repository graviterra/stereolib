import TetraStereo.Combinatorics.UniversalMolClarSixPureLinks

/-! # Binary subdivision of a phase family

One representative for each class of linked nonzero rows
suffices. Conditioning on either of two possible edge values
joins two classes. The next edge may depend on that choice.
-/
namespace TetraStereo.Clar.Six.Phases
open Finset
open scoped Classical
noncomputable section

variable {H X : Type*} {a : H → ℂ} {F T : Set (H → ℂ)} {p q i j : H} {S : Finset H}

structure Covers (a : H → ℂ) (F : Set (H → ℂ)) (S : Finset H) : Prop where
  active : ∀ i ∈ S, a i ≠ 0
  hits : ∀ p, a p ≠ 0 → ∃ i ∈ S, Linked F p i

theorem Covers.reduce (c : Covers a F S) (l : Lengths a F) (s : T ⊆ F)
    (j0 : j ∈ S) (n : i ≠ j) (a₀ : a i ≠ 0) (e : Linked T i j) :
    Covers a T (S.erase i) := by
  refine ⟨fun k m => c.active k (mem_of_mem_erase m),?_⟩
  intro t u
  obtain ⟨k,m,b⟩ := c.hits t u
  by_cases h : k = i
  · subst k
    exact ⟨j,mem_erase.mpr ⟨n.symm,j0⟩,(l.sub s).join a₀ (b.sub s) e⟩
  exact ⟨k,mem_erase.mpr ⟨h,m⟩,b.sub s⟩

theorem Covers.pivot (c : Covers a F S) (l : Lengths a F) (n : ¬Linked F p q) :
    ∃ i ∈ S, 1 < S.card ∧ ∀ T ⊆ F, Linked T p q → Covers a T (S.erase i) := by
  have x := l.ne n
  have y := l.ne (p := q) (q := p) (fun h => n h.swap)
  obtain ⟨i,u,r⟩ := c.hits _ x
  obtain ⟨j,v,t⟩ := c.hits _ y
  have k := c.active i u
  have d : i ≠ j := by
    rintro rfl
    exact n (l.join k r t.swap)
  refine ⟨i,u,one_lt_card.mpr ⟨i,u,j,v,d⟩,fun T s e => ?_⟩
  exact c.reduce l s v d k ((l.sub s).join x (r.swap.sub s) ((l.sub s).join y e (t.sub s)))

def level (F : Set (H → ℂ)) (p q : H) (z : ℂ) :=
  {f ∈ F | edge f p q = z}

theorem level_sub (F : Set (H → ℂ)) (p q : H) (z : ℂ) : level F p q z ⊆ F :=
  fun _ h => h.1

theorem level_link (F : Set (H → ℂ)) (p q : H) (z : ℂ) : Linked (level F p q z) p q :=
  fun _ h _ k => h.2.trans k.2.symm

theorem count (obj : (H → ℂ) → X)
    (respects : ∀ f g, (∀ p q, edge f p q = edge g p q) → obj f = obj g)
    (l : Lengths a F) (c : Covers a F S) (split : ∀ T ⊆ F, Splits T) :
    ∃ B : Finset X, (B : Set X) = obj '' F ∧ B.card ≤ 2^(S.card-1) := by
  induction S using Finset.strongInductionOn generalizing F with
  | _ S ih =>
    rcases F.eq_empty_or_nonempty with rfl | ⟨f,m⟩
    · exact ⟨∅,by simp,by simp⟩
    rcases split F (Set.Subset.refl _) with e|⟨p,q,n,z,w,t⟩
    · refine ⟨{obj f},?_,by rw [card_singleton];exact Nat.one_le_two_pow⟩
      ext x
      rw [mem_coe,mem_singleton,Set.mem_image]
      constructor
      · rintro rfl
        exact ⟨f,m,rfl⟩
      rintro ⟨g,h,rfl⟩
      exact respects _ _ (fun p q => e p q g h f m)
    obtain ⟨i,u,d,h⟩ := c.pivot l n
    have child (v : ℂ) :=
      ih (S.erase i) (erase_ssubset u) (l.sub (level_sub F p q v))
        (h _ (level_sub F p q v) (level_link F p q v))
        (fun _ k => split _ (k.trans (level_sub F p q v)))
    obtain ⟨B,e,b⟩ := child z
    obtain ⟨C,g,k⟩ := child w
    have union : level F p q z ∪ level F p q w = F := by
      ext r
      exact ⟨fun x => x.elim And.left And.left,fun x =>
        (t r x).imp (And.intro x) (And.intro x)⟩
    refine ⟨B ∪ C,by rw [coe_union,e,g,←Set.image_union,union],?_⟩
    apply (card_union_le B C).trans
    apply (Nat.add_le_add b k).trans
    have i0 := card_erase_add_one u
    have v : S.card - 1 = ((S.erase i).card - 1) + 1 := by omega
    rw [v,pow_succ,mul_two]

assert_kernel_only Covers.pivot
assert_kernel_only count
end
end TetraStereo.Clar.Six.Phases
