import TetraStereo.Combinatorics.UniversalOrbitGeometrySignFast
import TetraStereo.Combinatorics.UniversalOrbitGeometrySignRoute

/-!
# A finite negative certificate for marked handedness

A graph trace lifts to a walk with actual geometric matches. Any
walk projects back, so failure always has a report of at most twice
the number of chiral path components. Each comparison takes place
between two components in full, allowing different incoming and
outgoing witnesses inside each component.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
open Relation UniversalStereo
variable {I : Type} {n : ℕ} {D : Set (XYZ I → ℝ)} {P : Panel (XYZ I) n}
  {m : Marking I} {E : Edges n} {u v : Node n} {x y : XYZ I → ℝ}

def Link (E : Edges n) (u v : Node n) := moves E u v = true

theorem Covers.pose (c : Covers D P) (i : Fin n) : ∃ x, (P i).Holds x := by
  obtain ⟨x,hx,e⟩ := c.cells i
  exact ⟨x,(e x).mpr (JoinedIn.refl hx)⟩

theorem project_walk (c : Covers D P) (e : Matches m P E)
    {b d : Bool} {i j : Fin n} (h : Walk m D x b y d)
    (hx : (P i).Holds x) (hy : (P j).Holds y) :
    ReflTransGen (Link E) (i,b) (j,d) := by
  induction h generalizing i j with
  | path p =>
    apply ReflTransGen.single
    simp only [Link,moves,if_true]
    exact (e.direct j i).mpr ⟨_,_,hy,c.follow hx p,rfl⟩
  | direct _ _ eq =>
    apply ReflTransGen.single
    simp only [Link,moves,if_true]
    exact (e.direct j i).mpr ⟨_,_,hy,hx,eq.symm⟩
  | mirror _ _ eq =>
    apply ReflTransGen.single
    simp only [Link,moves]
    rw [if_neg (by simp)]
    exact (e.mirror j i).mpr ⟨_,_,hy,hx,eq⟩
  | trans p _ ih ik =>
    obtain ⟨k,hk⟩ := c.cover _ p.mem.2
    exact (ih hx hk).trans (ik hk hy)

theorem lift_edge (c : Covers D P) (e : Matches m P E)
    (h : Link E u v) (hx : (P u.1).Holds x) (hy : (P v.1).Holds y) :
    Walk m D x u.2 y v.2 := by
  unfold Link moves at h
  split at h
  · rename_i same
    obtain ⟨w,z,hw,hz,eq⟩ := (e.direct _ _).mp h
    rw [← same]
    exact .trans (.path (c.join hx hz)) (.trans
      (.direct (c.member hz) (c.member hw) eq.symm) (.path (c.join hw hy)))
  rename_i ne
  obtain ⟨w,z,hw,hz,eq⟩ := (e.mirror _ _).mp h
  have flip : v.2 = !u.2 := by revert ne; cases u.2 <;> cases v.2 <;> simp
  rw [flip]
  exact .trans (.path (c.join hx hz)) (.trans
    (.mirror (c.member hz) (c.member hw) eq) (.path (c.join hw hy)))

theorem lift_walk (c : Covers D P) (e : Matches m P E)
    (h : ReflTransGen (Link E) u v) (hx : (P u.1).Holds x) (hy : (P v.1).Holds y) :
    Walk m D x u.2 y v.2 := by
  induction h generalizing y with
  | refl => exact .path (c.join hx hy)
  | @tail w _ _ step ih =>
    obtain ⟨_,hz⟩ := c.pose w.1
    exact (ih hz).trans (lift_edge c e step hz hy)

theorem route_walk (c : Covers D P) (e : Matches m P E) :
    (route E).isSome = true ↔ ∃ x, Walk m D x false x true := by
  rw [route_iff]
  constructor
  · rintro ⟨i,p⟩
    obtain ⟨x,hx⟩ := c.pose i
    exact ⟨x,lift_walk c e (u := (i,false)) (v := (i,true)) p hx hx⟩
  rintro ⟨x,p⟩
  obtain ⟨i,hx⟩ := c.cover x p.mem.1
  exact ⟨i,project_walk c e p hx hx⟩

variable [DecidableEq I]

def report (atoms : List I) (m : Marking I) (φ : Formula (XYZ I)) :=
  let P := panel (coordinates atoms) (locusF atoms m φ)
  route (graph atoms m P)

variable [Fintype I] {atoms : List I} (full : ∀ i, i ∈ atoms) (m : Marking I)
  (φ : Formula (XYZ I))
include full

theorem report_iff : (report atoms m φ).isSome = true ↔ fast atoms m φ = none := by
  rw [fast_none full]
  exact route_walk (chart full m φ) (graph_matches full m _)

theorem report_some {t} (ok : report atoms m φ = some t) :
    let g := locusF atoms m φ
    let P := panel (coordinates atoms) g
    let E := graph atoms m P
    Trace (moves E) (t.1,false) (t.1,true) t.2 ∧
      t.2.length ≤ 2 * Nat.card (ZerothHomotopy (locus m (domain φ))) ∧
      ∀ x, (P t.1).Holds x → Walk m (locus m (domain φ)) x false x true := by
  have h := route_some ok
  refine ⟨h.1,?_,fun x hx => lift_walk (chart full m φ) (graph_matches full m _)
    (u := (t.1,false)) (v := (t.1,true)) h.1.path hx hx⟩
  rw [← locusF_domain full,← census_count (covers_coordinates atoms full)]
  exact h.2

assert_kernel_only Covers.pose
assert_kernel_only project_walk
assert_kernel_only lift_edge
assert_kernel_only lift_walk
assert_kernel_only route_walk
assert_kernel_only report_iff
assert_kernel_only report_some

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
