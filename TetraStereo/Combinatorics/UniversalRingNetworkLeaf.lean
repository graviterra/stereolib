import TetraStereo.Combinatorics.UniversalRingNetworkJoint

/-!
# Why a single terminal site suffices for ordinary reconstruction

Only the position of one terminal site changes.  The terminal bond
restricts it to a sphere, and every nontrivial permutation still
preserving the metric can be broken by avoiding one plane on that
sphere.  There are at least four sites but no noncollinearity,
genericity, graph connectivity or bond-length assumptions.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network
open HexagonStrip Filter Topology Set Equiv Recover Flex Universal.Choice.Orbit
open scoped InnerProductSpace

variable {I : Type} {bond : I → I → Prop} {p : I → V} {i j : I}

/-- Each incident bond of i, in either direction, is with j.
An isolated site is also allowed. -/
def Leaf (bond : I → I → Prop) (i j : I) :=
  i ≠ j ∧ ∀ k, bond i k ∨ bond k i → k = j

private theorem sphere_contrast {x a b c : V} (xa : x ≠ a) (bc : b ≠ c) :
    ∃ᶠ y in 𝓝 x, ‖y-a‖^2 = ‖x-a‖^2 ∧
      ‖y-b‖^2 - ‖y-c‖^2 ≠ ‖x-b‖^2 - ‖x-c‖^2 := by
  have off {z : V} (hz : z ≠ 0) : Off z (a-a) :=
    ⟨z,by simp,(real_inner_self_pos.mpr hz).ne'⟩
  apply (turn (off (sub_ne_zero.mpr xa)) (off (sub_ne_zero.mpr bc))).mono
  rintro y ⟨r,_,tilt⟩
  refine ⟨r,fun e => tilt ?_⟩
  simp only [norm_sub_sq_real] at e
  rw [real_inner_comm]
  simp only [inner_sub_left,inner_sub_right]
  linarith only [e]

private theorem Leaf.locked (h : Leaf bond i j) {q : I → V}
    (stay : ∀ k, k ≠ i → q k = p k)
    (radius : table q (i,j) = table p (i,j)) :
    Locked bond p q := by
  intro x y e
  by_cases a : x = i
  · subst x
    rw [h.2 y (.inl e)]
    exact radius
  by_cases b : y = i
  · subst y
    rw [h.2 x (.inr e)]
    simpa only [table,norm_sub_rev (q j) (q i),norm_sub_rev (p j) (p i)] using radius
  simp only [table,stay x a,stay y b]

private theorem swing (ij : i ≠ j) (inj : Function.Injective p)
    {b c : I} (bi : b ≠ i) (ci : c ≠ i) (bc : b ≠ c) :
    ∃ᶠ q in 𝓝 p, (∀ k, k ≠ i → q k = p k) ∧ table q (i,j) = table p (i,j) ∧
      table q (i,b) - table q (i,c) ≠ table p (i,b) - table p (i,c) := by
  classical
  let f := Function.update p i
  have ct : Continuous f := continuous_const.update i continuous_id
  have lim : Tendsto f (𝓝 (p i)) (𝓝 p) := by
    simpa [f] using ct.tendsto (p i)
  apply lim.frequently
  apply (sphere_contrast (inj.ne ij) (inj.ne bc)).mono
  rintro y ⟨r,neq⟩
  exact ⟨fun k ne => Function.update_of_ne ne _ _,
    by simpa [f,table,ij.symm] using r,
    by simpa [f,table,bi,ci] using neq⟩

variable [Fintype I]

/-- If the permutation fixes i, avoid the bisector of two sites it
interchanges or otherwise moves. If it moves i, compare with a
distance between two stationary sites. -/
private theorem break_one (ij : i ≠ j) (n : 4 ≤ Fintype.card I)
    (inj : Function.Injective p) {g : Perm I} (ne : g ≠ 1)
    (atP : Preserved (table p) g) :
    ∃ᶠ q in 𝓝 p, (∀ k, k ≠ i → q k = p k) ∧ table q (i,j) = table p (i,j) ∧
      ¬ Preserved (table q) g := by
  classical
  by_cases gi : g i = i
  · obtain ⟨k,hk⟩ : ∃ k, g k ≠ k := by
      by_contra! same
      exact ne (Equiv.ext same)
    have ki : k ≠ i := by rintro rfl; exact hk gi
    have gki : g k ≠ i := fun e => ki (g.injective (e.trans gi.symm))
    apply (swing ij inj gki ki hk).mono
    rintro q ⟨s,r,d⟩
    refine ⟨s,r,fun atQ => d ?_⟩
    have p' := atP i k
    have q' := atQ i k
    rw [gi] at p' q'
    rw [q',p',sub_self,sub_self]
  have size : ({i,j,g⁻¹ i} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_three n
  obtain ⟨k,_,hk⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
  have gki : g k ≠ i := fun e => hk.2.2 ((g.eq_symm_apply).mpr e)
  apply (swing ij inj hk.1 ij.symm hk.2.1).mono
  rintro q ⟨s,r,d⟩
  refine ⟨s,r,fun atQ => d ?_⟩
  have fixed : table q (g i,g k) = table p (g i,g k) := by
    simp only [table,s _ gi,s _ gki]
  rw [← atQ i k,← atP i k,fixed,r]

private theorem stable (p : I → V) :
    ∀ᶠ q in 𝓝 p, ∀ g : Perm I,
      ¬ Preserved (table p) g → ¬ Preserved (table q) g := by
  classical
  rw [eventually_all]
  intro g
  by_cases h : Preserved (table p) g
  · exact Eventually.of_forall fun _ no => (no h).elim
  simp only [← relabel_iff] at h ⊢
  have op := (isClosed_eq ((relabel_cont g).comp continuous_table) continuous_table).isOpen_compl
  have t : ∀ᶠ q in 𝓝 p, relabel g (table q) ≠ table q := op.mem_nhds h
  exact t.mono fun _ n _ => n

/-- One sphere suffices for all permutations, even those unrelated
to the skeleton. All sites except i retain their original positions. -/
theorem Leaf.separate_one (h : Leaf bond i j) (n : 4 ≤ Fintype.card I)
    (hp : Function.Injective p) :
    ∃ᶠ q in 𝓝 p, (∀ k, k ≠ i → q k = p k) ∧ Locked bond p q ∧
      Function.Injective q ∧ table q ∈ cell (table p) ∧ free (table q) := by
  classical
  have near : ∀ᶠ q in 𝓝 p, table q ∈ cell (table p) :=
    (continuous_table.tendsto p).eventually ((cell_open _).mem_nhds (center _))
  rw [frequently_iff]
  intro U hu
  obtain ⟨W,sub,op,inside⟩ := mem_nhds_iff.mp (inter_mem hu near)
  let valid (q : I → V) := q ∈ W ∧ Function.Injective q ∧
    (∀ k, k ≠ i → q k = p k) ∧ table q (i,j) = table p (i,j)
  let test (q : I → V) (g : Perm I) := Preserved (table q) g → g = 1
  have init : ∃ q, valid q := ⟨p,inside,hp,fun _ _ => rfl,rfl⟩
  obtain ⟨q,⟨u,inj,stay,radius⟩,good⟩ := fulfill valid test init (by
    rintro q ⟨u,inj,stay,radius⟩ g bad
    obtain ⟨atQ,ne⟩ := Classical.not_imp.mp bad
    have inW : ∀ᶠ z in 𝓝 q, z ∈ W := op.mem_nhds u
    obtain ⟨z,⟨s,r,no⟩,v,f,keep⟩ := ((break_one h.1 n inj ne atQ).and_eventually
      (inW.and ((keep_injective inj).and (stable q)))).exists
    exact ⟨z,⟨v,f,fun k d => (s k d).trans (stay k d),r.trans radius⟩,
      fun a ok az => ok (Classical.byContradiction fun t => keep a t az),
      fun e => (no e).elim⟩)
  exact ⟨q,(sub u).1,stay,h.locked stay radius,inj,(sub u).2,good⟩

theorem Leaf.separate (h : Leaf bond i j) (n : 4 ≤ Fintype.card I)
    (hp : Function.Injective p) :
    ∃ᶠ q in 𝓝 p, Locked bond p q ∧ Function.Injective q ∧
      table q ∈ cell (table p) ∧ free (table q) :=
  (h.separate_one n hp).mono fun _ t => t.2

theorem Leaf.reconstruction (h : Leaf bond i j) (n : 4 ≤ Fintype.card I)
    (hp : Function.Injective p) {U : Set (I → V)} (hu : IsOpen U) (inside : p ∈ U) :
    ∃ᶠ q in 𝓝 p, q ∈ U ∧ (∀ k, k ≠ i → q k = p k) ∧ Locked bond p q ∧
      Function.Injective q ∧ free (table q) ∧
      ∀ m, Marks bond m → ∀ (Y : Type) (read : Table I → Y), Faithful m read →
        recover (table q) (cluster read (available bond p U) (table p) (table q)) =
          (stabilizer m (table p) : Set (Perm I)) := by
  have near := nearby_copies hu inside ((cell_open (table p)).mem_nhds (center _))
  have inU : ∀ᶠ q in 𝓝 p, q ∈ U := hu.mem_nhds inside
  apply ((h.separate_one n hp).and_eventually (inU.and near)).mono
  rintro q ⟨⟨stay,lock,inj,c,asym⟩,u,avail⟩
  exact ⟨u,stay,lock,inj,asym,fun _ hm _ _ faith =>
    exact_recovery faith c asym fun g b =>
      copies_locked lock inj (supported hm b) (avail g b.2).2⟩

assert_kernel_only Leaf.separate_one
assert_kernel_only Leaf.separate
assert_kernel_only Leaf.reconstruction

end TetraStereo.Combinatorics.RingBoundary.Network
