import TetraStereo.Combinatorics.UniversalMolGuard

/-! # Maximal disjoint pairs of vertices and edges

A singleton test for c against ab can be dropped whenever c has a
neighbor outside {a,b}. The segment to that neighbor already has to
avoid ab. Thus isolated atoms, leaves and degree-two triangle vertices
are the only sources of residual singleton tests. This uses no metric
hypothesis, valence law or connectivity assumption.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolGuard
open TetraStereo.OneCenter HexagonStrip MolQuery MolDecalin
open private distinct from TetraStereo.Combinatorics.UniversalMolClearanceSite
open private site from TetraStereo.Combinatorics.UniversalMolGuard

variable (m : RawMolecule)

def incidentEdges (es : List (Edge m)) (c : Fin m.atomCount) : List (Edge m) :=
  es.filter fun f => decide (f.1 = c ∨ f.2 = c)

def keep (c : Fin m.atomCount) (adj : List (Edge m)) (e : Edge m) : Bool :=
  decide (e.1 ≠ c ∧ e.2 ≠ c) && adj.all fun f =>
    decide (f.1 = e.1 ∨ f.1 = e.2 ∨ f.2 = e.1 ∨ f.2 = e.2)

def sparseSites (es : List (Edge m)) : Rows m :=
  (List.finRange m.atomCount).flatMap fun c =>
    let adj := incidentEdges m es c
    (es.filter (keep m c adj)).map fun e => .disjoint e.1 e.2 c c

def sparseRows : Rows m :=
  let es := edges m
  sparseSites m es ++ pairRows m es

/-- All neighbors of the site lie among the two endpoints. -/
def Confined (a b c : Fin m.atomCount) : Prop :=
  ∀ d : Fin m.atomCount, 0 < m.bondOrder c d → d = a ∨ d = b

theorem keep_iff (a b c : Fin m.atomCount) :
    keep m c (incidentEdges m (edges m) c) (a,b) = true ↔
      a ≠ c ∧ b ≠ c ∧ Confined m a b c := by
  simp only [keep,incidentEdges,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    Prod.forall,List.mem_filter,mem_edges,and_imp]
  constructor
  · rintro ⟨⟨ac,bc⟩,h⟩
    refine ⟨ac,bc,?_⟩
    intro d cd
    rcases lt_or_gt_of_ne (distinct cd) with u|v
    · simpa only [Ne.symm ac,Ne.symm bc,false_or] using h c d u cd (Or.inl rfl)
    simpa only [Ne.symm ac,Ne.symm bc,or_false] using
      h d c v ((m.bondOrder_symm c d) ▸ cd) (Or.inr rfl)
  rintro ⟨ac,bc,h⟩
  refine ⟨⟨ac,bc⟩,?_⟩
  rintro x y _ xy (rfl|rfl)
  · exact Or.inr (Or.inr (h y xy))
  rcases h x ((m.bondOrder_symm x y) ▸ xy) with r|r
  · exact Or.inl r
  exact Or.inr (Or.inl r)

theorem sparseRows_iff (p : PointMap m) (inj : Function.Injective p) :
    (∀ c ∈ sparseRows m, c.Holds p) ↔ Embedded m p := by
  rw [← rows_iff m p inj]
  simp only [sparseRows,rows,List.forall_mem_append,pairs_iff]
  simp only [sparseSites,siteRows,List.forall_mem_flatMap,
    List.forall_mem_map,Prod.forall,List.mem_filter,List.mem_finRange,mem_edges,
    keep_iff,decide_eq_true_eq,true_and,true_implies,and_imp,Constraint.Holds]
  constructor
  · rintro ⟨h,pairs⟩
    refine ⟨?_,pairs⟩
    intro a b lt ab c ac bc
    by_cases hc : Confined m a b c
    · exact h c a b lt ab ac bc hc
    unfold Confined at hc
    push Not at hc
    obtain ⟨d,cd,da,db⟩ := hc
    apply site.mpr
    intro s hs
    simpa only [along,zero_smul,add_zero] using
      pairs a b ab c d cd ac da.symm bc db.symm s 0 hs ⟨le_rfl,zero_le_one⟩
  exact fun ⟨h,pairs⟩ => ⟨fun c a b lt ab ac bc _ => h a b lt ab c ac bc,pairs⟩

/-- In particular this applies to a triangle-free graph in which every
atom has two distinct neighbors. -/
theorem pairRows_iff (p : PointMap m) (inj : Function.Injective p)
    (extendSite : ∀ a b : Fin m.atomCount, 0 < m.bondOrder a b →
      ∀ c, a ≠ c → b ≠ c → ¬ Confined m a b c) :
    (∀ c ∈ pairRows m (edges m), c.Holds p) ↔ Embedded m p := by
  rw [← sparseRows_iff m p inj]
  simp only [sparseRows,List.forall_mem_append,sparseSites,List.forall_mem_flatMap,
    List.forall_mem_map,Prod.forall,List.mem_filter,mem_edges,keep_iff,and_imp]
  exact ⟨fun h => ⟨fun c _ a b _ ab ac bc hc => False.elim
    (extendSite a b ab c ac bc hc),h⟩,And.right⟩

/-- A site with two different neighbors can only be retained opposite
the bond between those very neighbors. -/
theorem Confined.two {a b c u v : Fin m.atomCount} (h : Confined m a b c)
    (cu : 0 < m.bondOrder c u) (cv : 0 < m.bondOrder c v) (ne : u ≠ v) :
    (u = a ∧ v = b) ∨ (u = b ∧ v = a) := by
  rcases h u cu with rfl|rfl <;> rcases h v cv with rfl|rfl <;> simp_all

theorem pairRows_iff_of_two (p : PointMap m) (inj : Function.Injective p)
    (neighbors : ∀ c : Fin m.atomCount, ∃ u v : Fin m.atomCount,
      0 < m.bondOrder c u ∧ 0 < m.bondOrder c v ∧ u ≠ v ∧ m.bondOrder u v = 0) :
    (∀ c ∈ pairRows m (edges m), c.Holds p) ↔ Embedded m p := by
  apply pairRows_iff m p inj
  intro a b ab c _ _ h
  obtain ⟨u,v,cu,cv,ne,uv⟩ := neighbors c
  rcases Confined.two m h cu cv ne with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (Nat.ne_of_gt ab) uv
  exact (Nat.ne_of_gt ab) ((m.bondOrder_symm _ _).trans uv)

assert_kernel_only Confined.two
assert_kernel_only pairRows_iff_of_two
assert_kernel_only keep_iff
assert_kernel_only sparseRows_iff
assert_kernel_only pairRows_iff

end TetraStereo.Combinatorics.UniversalStereo.MolGuard
