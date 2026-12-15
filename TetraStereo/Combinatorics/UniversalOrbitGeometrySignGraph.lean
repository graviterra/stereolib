import TetraStereo.Combinatorics.UniversalOrbitGeometrySignMatrix
import TetraStereo.Combinatorics.UniversalOrbitGeometrySignWalk

/-!
# From chiral path components to signed graph edges

For each ordered pair of components, ask for a proper match and a mirror
match independently. These tests range over both components in full.
Every true flag has a pair of real algebraic witnesses.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
open UniversalStereo
variable {α I : Type} {n : ℕ}

abbrev Panel (α : Type) (n : ℕ) := Fin n → Formula α

structure Covers (D : Set (α → ℝ)) (P : Panel α n) : Prop where
  cover : ∀ x ∈ D, ∃ i, (P i).Holds x
  cells : ∀ i, ∃ u ∈ D, ∀ x, (P i).Holds x ↔ JoinedIn D u x

variable {D : Set (α → ℝ)} {P : Panel α n} {i : Fin n} {x y : α → ℝ}

theorem Covers.member (c : Covers D P) (h : (P i).Holds x) : x ∈ D := by
  obtain ⟨_,_,e⟩ := c.cells i
  exact ((e x).mp h).target_mem

theorem Covers.join (c : Covers D P) (h : (P i).Holds x) (k : (P i).Holds y) :
    JoinedIn D x y := by
  obtain ⟨_,_,e⟩ := c.cells i
  exact ((e x).mp h).symm.trans ((e y).mp k)

theorem Covers.follow (c : Covers D P) (h : (P i).Holds x) (p : JoinedIn D x y) :
    (P i).Holds y := by
  obtain ⟨_,_,e⟩ := c.cells i
  exact (e y).mpr (((e x).mp h).trans p)

variable [DecidableEq α]

def panel (xs : List α) (g : Formula α) : Panel α (census xs g).length :=
  let cells := ((census xs g).map (block xs g)).toArray
  fun i => cells[i.val]'(by simp [cells])

theorem panel_apply (xs : List α) (g : Formula α) (i : Fin (census xs g).length) :
    panel xs g i = block xs g ((census xs g).get i) := by
  simp [panel]

theorem panel_covers [Fintype α] {xs : List α} (full : ∀ i, i ∈ xs) (g : Formula α) :
    Covers (domain g) (panel xs g) := by
  constructor
  · intro u hu
    obtain ⟨r,hr,h⟩ := census_covers full (f := g) hu
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨j,by rwa [panel_apply]⟩
  intro j
  have mem := List.get_mem (census xs g) j
  obtain ⟨tags,u,hu,hg⟩ := (verify_iff full _ _).mp (census_sound full mem)
  exact ⟨u,hg,fun v => by rw [panel_apply,block_iff full tags hu hg]⟩

def edgeF (a b : Formula α) (r : Formula (α ⊕ α)) :=
  ((a.rename Sum.inl).and (b.rename Sum.inr)).and r

def hit (xs : List α) (a b : Formula α) (r : Formula (α ⊕ α)) :=
  decideSat (copies xs) (edgeF a b r)

theorem hit_iff {xs : List α} (full : ∀ i, i ∈ xs) (a b : Formula α) (r : Formula (α ⊕ α)) :
    hit xs a b r = true ↔ ∃ x y, a.Holds x ∧ b.Holds y ∧ r.Holds (Sum.elim x y) := by
  simp only [hit,decideSat_iff _ _ (copies_full full),Formula.Sat,edgeF,Formula.Holds,
    Formula.holds_rename]
  constructor
  · rintro ⟨u,⟨ha,hb⟩,h⟩
    have e : Sum.elim (u ∘ Sum.inl) (u ∘ Sum.inr) = u := by funext j; cases j <;> rfl
    exact ⟨_,_,ha,hb,by rwa [e]⟩
  rintro ⟨u,v,ha,hb,h⟩
  exact ⟨Sum.elim u v,⟨ha,hb⟩,h⟩

theorem edge_witness {xs : List α} (full : ∀ i, i ∈ xs)
    (a b : Formula α) (r : Formula (α ⊕ α)) :
    hit xs a b r = true ↔
      ∃ t, extract (copies xs) (edgeF a b r) = some t ∧ (∃! w, States t w) ∧
        ∀ w, States t w → ((a.Holds (w ∘ Sum.inl) ∧ b.Holds (w ∘ Sum.inr)) ∧ r.Holds w) ∧
          ∀ j, IsAlgebraic ℚ (w j) := by
  have all := copies_full full
  rw [hit,decideSat_iff _ _ all,extract_exact all]
  simp only [edgeF,Formula.Holds,Formula.holds_rename]

def edges (xs : List α) (P : Panel α n) (d r : Formula (α ⊕ α)) : Edges n :=
  fun i j => (hit xs (P i) (P j) d,hit xs (P i) (P j) r)

variable [DecidableEq I]

def graph (atoms : List I) (m : Marking I) (P : Panel (XYZ I) n) : Edges n :=
  edges (coordinates atoms) P (compareF atoms m false) (mirrorF atoms m)

structure Matches (m : Marking I) (P : Panel (XYZ I) n) (E : Edges n) : Prop where
  direct : ∀ i j, (E i j).1 = true ↔
    ∃ x y, (P i).Holds x ∧ (P j).Holds y ∧ orbit m false x = orbit m false y
  mirror : ∀ i j, (E i j).2 = true ↔
    ∃ x y, (P i).Holds x ∧ (P j).Holds y ∧ orbit m false x = orbit m false (-y)

theorem graph_matches {atoms : List I} (full : ∀ i, i ∈ atoms)
    (m : Marking I) (P : Panel (XYZ I) n) : Matches m P (graph atoms m P) := by
  constructor <;> intro i j <;>
    simp only [graph,edges,hit_iff (covers_coordinates _ full),compareF_iff full,mirrorF_iff full]

assert_kernel_only Covers.member
assert_kernel_only Covers.join
assert_kernel_only Covers.follow
assert_kernel_only panel_apply
assert_kernel_only panel_covers
assert_kernel_only hit_iff
assert_kernel_only edge_witness
assert_kernel_only graph_matches

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
