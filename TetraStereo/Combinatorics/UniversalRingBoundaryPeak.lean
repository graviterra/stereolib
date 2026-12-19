import TetraStereo.Combinatorics.UniversalRingBoundaryBranch

/-!
# Recover the symmetry order as the maximum local ambiguity

For every sufficiently small observation window around the given table,
count how many distinct feasible labelled tables in the window give
one unlabelled reading. The largest such count is the symmetry order
at the center. No invariance of the open placement domain is required.
-/
namespace TetraStereo.Combinatorics.RingBoundary
open Universal.Choice.Orbit Equiv Filter Topology Set HexagonStrip
noncomputable section

variable {I Y : Type} [Fintype I] {U : Set (I → V)} {p : I → V}

/-- A symmetry of p lets us put every relabelled perturbation back
near p by the inverse of one fixed spatial isometry. -/
theorem nearby_copies (hu : IsOpen U) (hp : p ∈ U) {B : Set (Table I)}
    (hb : B ∈ 𝓝 (table p)) :
    ∀ᶠ q in 𝓝 p, ∀ g : Perm I, Preserved (table p) g →
      relabel g (table q) ∈ B ∩ table '' U := by
  rw [eventually_all]
  intro g
  by_cases a : Preserved (table p) g
  · obtain ⟨R,e⟩ := (preserved_iff p g).mp a
    let back : (I → V) → I → V := fun q i => R.symm (q (g i))
    have fixed : back p = p := funext fun i => by simp [back,← e]
    have ct : Continuous back := continuous_pi fun i =>
      R.symm.continuous.comp (continuous_apply (g i))
    have ok : ∀ᶠ q in 𝓝 p, back q ∈ U :=
      ct.continuousAt (hu.mem_nhds (fixed.symm ▸ hp : back p ∈ U))
    have shows : ∀ᶠ q in 𝓝 p, table (back q) ∈ B :=
      (continuous_table.comp ct).continuousAt (x := p) (by simpa only [Function.comp_apply,fixed] using hb)
    filter_upwards [ok,shows] with q hq hshow _
    have eq : table (back q) = relabel g (table q) := by
      funext ⟨i,j⟩
      simp only [table,back,relabel,← dist_eq_norm,R.symm.dist_eq]
    rw [← eq]
    exact ⟨hshow,back q,hq,rfl⟩
  exact Eventually.of_forall fun _ t => (a t).elim

def localSizes (read : Table I → Y) (A : Set (Table I)) :=
  (fun E => (A ∩ {F | read E = read F}).ncard) '' A

variable [DecidableEq I] (m : Marking I) {read : Table I → Y}

open scoped Classical in
theorem peak (h : Faithful m read) (hn : 3 ≤ Fintype.card I)
    (hu : IsOpen U) (hp : p ∈ U) :
    ∃ W ∈ 𝓝 (table p), ∀ B ∈ 𝓝 (table p), B ⊆ W →
      IsGreatest (localSizes read (B ∩ table '' U))
        (fixes m (table '' U) ⟨_,p,hp,rfl⟩).card := by
  let D : table '' U := ⟨_,p,hp,rfl⟩
  let G := fixes m (table '' U) D
  obtain ⟨W,w,sep⟩ := isolate (table p)
  refine ⟨W,w,fun B b sub => ?_⟩
  let A := B ∩ table '' U
  let labels (E : Table I) := G.image (fun g => relabel g E)
  have cover (E) (e : E ∈ A) : A ∩ {F | read E = read F} ⊆ (labels E : Set (Table I)) := by
    rintro F ⟨f,eq⟩
    obtain ⟨g,a,rfl⟩ := (h _ _).mp eq
    exact Finset.mem_image.mpr ⟨g,(mem_fixes m _ D g).mpr ⟨a,sep _ (sub e.1) g (sub f.1)⟩,rfl⟩
  constructor
  · obtain ⟨q,free,near⟩ := ((mem_closure_iff_frequently.mp (dense_asymmetric hn p)).and_eventually
      (nearby_copies hu hp b)).exists
    have e : table q ∈ A := near (Equiv.refl I) (fun _ _ => rfl)
    refine ⟨table q,e,?_⟩
    have exactFiber : A ∩ {F | read (table q) = read F} = (labels (table q) : Set (Table I)) := by
      refine Set.Subset.antisymm (cover _ e) ?_
      intro F f
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp f
      obtain ⟨a,v⟩ := (mem_fixes m _ D g).mp hg
      exact ⟨near g v,(h _ _).mpr ⟨g,a,rfl⟩⟩
    change (A ∩ {F | read (table q) = read F}).ncard = G.card
    rw [exactFiber,Set.ncard_coe_finset]
    apply Finset.card_image_iff.mpr
    intro g _ k _ eq
    have iden : k.symm.trans g = Equiv.refl I := by
      apply free
      intro i j
      have t := congrFun (show relabel g (table q) = relabel k (table q) from eq)
        (k.symm i,k.symm j)
      simpa only [relabel,table,Equiv.trans_apply,Equiv.apply_symm_apply] using t
    exact Equiv.ext fun i => by simpa using Equiv.congr_fun iden (k i)
  · rintro _ ⟨E,e,rfl⟩
    exact (Set.ncard_le_ncard (cover E e) (labels E).finite_toSet).trans
      (by rw [Set.ncard_coe_finset]; exact Finset.card_image_le)

assert_kernel_only nearby_copies
assert_kernel_only peak

end
end TetraStereo.Combinatorics.RingBoundary
