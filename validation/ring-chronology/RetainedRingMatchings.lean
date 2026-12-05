import FusedVacancyWeights
import MancudePartnerMatching

/-! A constrained matching for prescribed primary systems. -/
namespace RetainedRingMatchings
open FusedVacancyWeights MancudePartnerMatching TetraStereo.OneCenter.RawMolecule
open private from_pairs to_pairs from MancudePartnerMatching

open TetraStereo.Engine.RingMancudePositions

/-- Each designated block contains the mate of each of its covered atoms. -/
def ClosedUnder (vs : List Nat) (mate : Nat → Nat) (blocks : List (List Nat)) : Prop :=
  ∀ b ∈ blocks, ∀ x ∈ vs, x ∈ b → mate x ∈ b

theorem restricted_matches_iff (adj blocks vs mate) :
    Matches (retainedAdj adj blocks) vs mate ↔ Matches adj vs mate ∧ ClosedUnder vs mate blocks := by
  constructor
  · intro h
    have step (x) (hx : x ∈ vs) := (h x hx).2.2.1
    simp only [retainedAdj,Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at step
    exact ⟨fun x hx => ⟨(h x hx).1,(h x hx).2.1,(step x hx).1,(h x hx).2.2.2⟩,
      fun b hb x hx xb => List.contains_iff_mem.mp (by rw [← (step x hx).2 b hb]; simpa using xb)⟩
  · rintro ⟨matching,closed⟩ x hx
    obtain ⟨mem,ne,edge,inv⟩ := matching x hx
    refine ⟨mem,ne,?_,inv⟩
    simp only [retainedAdj,edge,Bool.true_and,List.all_eq_true,beq_iff_eq]
    intro b hb
    have both : x ∈ b ↔ mate x ∈ b :=
      ⟨closed b hb x hx,fun h => inv ▸ closed b hb (mate x) mem h⟩
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using both

theorem feasible_iff (adj blocks sites v) (symm : ∀ x y, adj x y = adj y x) (nd : sites.Nodup) :
    v ∈ retainedVacancySites adj sites blocks ↔ v ∈ sites ∧ (∀ b ∈ blocks, v ∉ b) ∧
      ∃ mate, Matches adj (sites.erase v) mate ∧ ClosedUnder (sites.erase v) mate blocks := by
  have rs : ∀ x y, retainedAdj adj blocks x y = retainedAdj adj blocks y x := by
    intro x y
    simp only [retainedAdj,symm x y]
    congr 1
    apply congrArg (blocks.all ·)
    funext b
    cases b.contains x <;> cases b.contains y <;> rfl
  rw [mem_retainedVacancySites]
  constructor
  · rintro ⟨mem,out,pairs⟩
    obtain ⟨mate,matching⟩ := from_pairs rs pairs (nd.erase v)
    exact ⟨mem,out,mate,(restricted_matches_iff ..).mp matching⟩
  · rintro ⟨mem,out,mate,m,closed⟩
    exact ⟨mem,out,to_pairs _ (nd.erase v) mate ((restricted_matches_iff ..).mpr ⟨m,closed⟩)⟩

/-- Every feasible site under a larger list of retained systems remains
feasible when constraints are removed, even for intersecting systems. -/
theorem weaken {adj sites small large v} (symm : ∀ x y, adj x y = adj y x) (nd : sites.Nodup)
    (included : ∀ b ∈ small, b ∈ large) (h : v ∈ retainedVacancySites adj sites large) :
    v ∈ retainedVacancySites adj sites small := by
  obtain ⟨mem,out,mate,m,closed⟩ := (feasible_iff _ _ _ _ symm nd).mp h
  exact (feasible_iff _ _ _ _ symm nd).mpr ⟨mem,fun b hb => out b (included b hb),
    mate,m,fun b hb => closed b (included b hb)⟩

def fluorenyl := perimeter 5 ++ [(1,5),(5,6),(6,7),(7,8),(8,2),(3,9),(9,10),(10,11),(11,12),(12,4)]
def benzenePair : List (List Nat) := [[1,2,5,6,7,8],[3,4,9,10,11,12]]
def faces : List (List Nat) := [[12,0,1,2,3,4],[12,4,5,6,7,8],[12,8,9,10,11,0]]

def eligible (edges : List Edge) (n : Nat) (blocks : List (List Nat)) :=
  retainedVacancySites (containsUndirectedEdge edges) (List.range n) blocks

theorem indenyl_retention : eligible indenyl 9 [[0,4,5,6,7,8]] = [1,3] := by decide +kernel

/-- Local vertex 0 is the fluorene bridge carbon, conventional locant 9. -/
theorem fluorenyl_retention : eligible fluorenyl 13 benzenePair = [0] := by decide +kernel

/-- For six-vertex faces, three distinct internal matched edges saturate the face.
Count how often each vacancy occurs among matchings maximizing saturated faces. -/
def maximalFaceCounts (edges : List Edge) (n : Nat) (sixFaces : List (List Nat)) :=
  let scores := (census edges n).map fun forms => forms.map fun ds => sixFaces.countP fun b =>
    ds.countP (fun (x,y) => b.contains x && b.contains y) == 3
  let best := scores.flatten.foldl max 0
  (best,scores.map (·.count best))

theorem fluorenyl_face_counts : maximalFaceCounts fluorenyl 13 benzenePair =
    (2,[4,0,0,0,0,0,0,0,0,0,0,0,0]) := by decide +kernel

/-- Maximizing hexagons eliminates the central phenalenyl vacancy (vertex 12).
The three overlapping faces admit two saturated faces at once. -/
theorem phenalenyl_face_counts : maximalFaceCounts phenalenyl 13 faces =
    (2,[0,1,0,1,0,1,0,1,0,1,0,1,0]) := by decide +kernel

theorem phenalenyl_free : eligible phenalenyl 13 [] = [1,3,5,7,9,11,12] := by decide +kernel

/-- The centre is in every six-membered face. Even requiring just one
of them to be saturated rules out the seventh historical vacancy site. -/
theorem every_face_excludes_centre : ∀ b ∈ faces, 12 ∉ eligible phenalenyl 13 [b] := by
  decide +kernel

end RetainedRingMatchings
assert_kernel_only RetainedRingMatchings.restricted_matches_iff
assert_kernel_only RetainedRingMatchings.feasible_iff
assert_kernel_only RetainedRingMatchings.indenyl_retention
assert_kernel_only RetainedRingMatchings.fluorenyl_retention
assert_kernel_only RetainedRingMatchings.fluorenyl_face_counts
assert_kernel_only RetainedRingMatchings.phenalenyl_face_counts
assert_kernel_only RetainedRingMatchings.phenalenyl_free
assert_kernel_only RetainedRingMatchings.weaken
assert_kernel_only RetainedRingMatchings.every_face_excludes_centre
