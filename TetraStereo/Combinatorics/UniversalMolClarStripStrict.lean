import TetraStereo.Combinatorics.UniversalMolClarStripNested

/-! # Strict accounting when an orbit surrounds another

A union of upward triangles has at least two points in its
westernmost column. Two new western neighbors there and two
new southern neighbors in different columns give four extra
cells. At equality in the interior count, no internal matched
edge can join two boundary cells.
-/
namespace TetraStereo.Clar.Hex.Strip
open Finset Equiv Dual
open scoped Classical
noncomputable section

theorem four_extra {U V : Finset Point} (r : U.Nonempty)
    (faces : ∀ p ∈ U, p ∈ V ∧ west p ∈ V ∧ south p ∈ V)
    (triple : ∀ p ∈ U, ∃ x, x ∈ U ∧ east x ∈ U ∧ north x ∈ U ∧ x.1 ≤ p.1) :
    U.card + 4 ≤ V.card := by
  obtain ⟨t,ht,mt⟩ := U.exists_min_image Prod.fst r
  obtain ⟨p,hp,e,n,m⟩ := triple t ht
  have w (q) (h : q ∈ U) : p.1 ≤ q.1 := m.trans (mt q h)
  have low (x : Point) (h : x ∈ U) : ∃ y ∈ U, y.1 = x.1 ∧ south y ∉ U := by
    obtain ⟨y,hy,my⟩ := (U.filter fun u => u.1 = x.1).exists_min_image Prod.snd
      ⟨x,mem_filter.mpr ⟨h,rfl⟩⟩
    obtain ⟨hy,k⟩ := mem_filter.mp hy
    exact ⟨y,hy,k,fun t => by have z := my _ (mem_filter.mpr ⟨t,k⟩);simp [south] at z⟩
  obtain ⟨q,hq,b,s⟩ := low _ hp
  obtain ⟨u,hu,d,l⟩ := low _ e
  let T : Finset Point := {west p,west (north p),south q,south u}
  have distinct (x y : Point) (a : x.1 ≠ y.1 ∨ x.2 ≠ y.2) : x ≠ y :=
    fun e => by subst y;simp at a
  have size : T.card = 4 := by
    have one : west p ≠ west (north p) := distinct _ _ (.inr (by simp [west,north]))
    have h : (east p).1 = p.1 + 1 := rfl
    have two : west p ≠ south q := distinct _ _ (.inl (by simp only [west,south];omega))
    have three : west p ≠ south u := distinct _ _ (.inl (by simp only [west,south];omega))
    have four : west (north p) ≠ south q :=
      distinct _ _ (.inl (by simp only [west,south,north];omega))
    have five : west (north p) ≠ south u :=
      distinct _ _ (.inl (by simp only [west,south,north];omega))
    have six : south q ≠ south u := distinct _ _ (.inl (by simp only [south];omega))
    simp [T,one,two,three,four,five,six]
  have sep : Disjoint U T := by
    apply disjoint_left.mpr
    intro z hz h
    have x := w _ hz
    simp only [T,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl
    · simp [west] at x
    · simp [west,north] at x
    · exact s hz
    exact l hz
  have t : T ⊆ V := insert_subset (faces _ hp).2.1 (insert_subset (faces _ n).2.1
    (insert_subset (faces _ hq).2.2 (singleton_subset_iff.mpr (faces _ hu).2.2)))
  have sub : U ∪ T ⊆ V := union_subset (fun _ h => (faces _ h).1) t
  rw [← size,← card_union_of_disjoint sep]
  exact card_le_card sub

variable {I K : Type*} [Fintype I] [Fintype K] {E : I → I → Prop} {P : Perm I}
  {q : K → Perm I} {a : Chart E} {B : Finset Point} {S : K → Finset (Face B)}
  (W : Family a P q S) {i : K}

include W
theorem Family.strict (G : Solid a B) (j : (children a S i).Nonempty) :
    3 * (children a S i).card + 4 ≤ (S i).card := by
  obtain ⟨le,sat⟩ := W.tally G i
  have n := card_pos.mpr j
  have rich := card_pos.mp (show 0 < (core a (S i)).card by omega)
  by_cases eq : (core a (S i)).card = 3 * (children a S i).card
  · obtain ⟨little,cover⟩ := sat eq
    let U := (core a (S i)).image a.R
    let V := (S i).image pos
    have full (p) (h : p ∈ U) : p ∈ V ∧ west p ∈ V ∧ south p ∈ V := by
      obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      obtain ⟨x,y,z⟩ := (mem_core r).mp hr
      exact ⟨projected (W.reg i).out x,projected (W.reg i).out y,projected (W.reg i).out z⟩
    have good (p) (h : p ∈ U) : ∃ x, x ∈ U ∧ east x ∈ U ∧ north x ∈ U ∧ x.1 ≤ p.1 := by
      obtain ⟨r,hr,rfl⟩ := mem_image.mp h
      obtain ⟨k,hk,m⟩ := cover _ hr
      obtain ⟨x,_,e⟩ := little _ hk
      have sub : (moved P (q k)).image a.R ⊆ U :=
        image_mono a.R (W.all_inside G (child.mp hk).1 (child.mp hk).2)
      have y := mem_image_of_mem a.R m
      rw [e] at sub y
      simp only [insert_subset_iff,singleton_subset_iff] at sub
      refine ⟨x.val,sub.1,sub.2.1,sub.2.2,?_⟩
      simp only [mem_insert,mem_singleton] at y
      rcases y with t|t|t <;> rw [t] <;> simp [east,north]
    have result := (four_extra (rich.image a.R) full good).trans (show V.card ≤ _ from card_image_le)
    rwa [card_image_of_injective _ a.ri,eq] at result
  have := (W.reg i).core_bound G rich
  omega

omit W [Fintype I] [Fintype K] in
def Border (D : Net (Edge E) (Face B)) (S : Finset (Face B)) (f : Face B) :=
  ∃ e, (Out D S e ∧ D.s e = f) ∨ (Into D S e ∧ D.t e = f)

theorem Family.no_chord (G : Solid a B)
    (tight : (core a (S i)).card = 3 * (children a S i).card)
    {e : Edge E} (h : PairIn (net a B) (S i) e)
    (u : Border (net a B) (S i) ((net a B).s e)) :
    price P e = 0 := by
  by_contra n
  have p : P (R e) = L e := by unfold price at n;split at n <;> tauto
  have m : ¬ Moves P (q i) (R e) := fun t => ((W.reg i).leaves _ |>.mpr ⟨t,p⟩).2 h.2
  have localR := (mem_union.mp ((W.reg i).right G (.inl h.1))).resolve_left (mt (mem_moved _).mp m)
  obtain ⟨little,cover⟩ := (W.tally G i).2 tight
  obtain ⟨j,hj,r⟩ := cover _ localR
  obtain ⟨f,one,_⟩ := little _ hj
  have em := ((W.reg j).leaves e).mpr ⟨(mem_moved _).mp r,p⟩
  have inner := em.1
  rw [one,mem_singleton] at inner
  obtain ⟨d,z⟩ := u
  rcases z with ⟨out,eq⟩|⟨ent,eq⟩
  · have face : Out (net a B) (S j) d := by
      rw [Out,one,mem_singleton,mem_singleton]
      exact ⟨eq.trans inner,fun k => unequal G d ((eq.trans inner).trans k.symm)⟩
    exact ((W.reg j).leaves _ |>.mp face).1
      (W.sw.sep i j (child.mp hj).1.symm _ (((W.reg i).leaves _).mp out).1)
  · have face : Into (net a B) (S j) d := by
      rw [Into,one,mem_singleton,mem_singleton]
      exact ⟨fun k => unequal G d (k.trans (eq.trans inner).symm),eq.trans inner⟩
    exact ((W.reg j).enters _ |>.mp face).1
      (W.sw.sep i j (child.mp hj).1.symm _ (((W.reg i).enters _).mp ent).1)

assert_kernel_only Family.strict
assert_kernel_only Family.no_chord
end
end TetraStereo.Clar.Hex.Strip
