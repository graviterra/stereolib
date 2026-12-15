import TetraStereo.Combinatorics.HexagonFrameFindLinks
import TetraStereo.Combinatorics.HexagonFrameFindGrow

/-!
# Automatic cover extraction from the graph

Try every legal first link. Start with its two rings and greedily add
any link whose source labels are known and whose destination introduces
a new label. A successful output is a valid propagation certificate and
uses at most one further link per atom. Failure on a complete list of
labels proves the absence of a propagation certificate, which by itself
does not rule out a spatial realization.
-/

namespace TetraStereo.Combinatorics.HexagonCage
variable {I : Type}
variable [Fintype I] [DecidableEq I]

def fromRoot (pool : List (Link I)) (l : Link I) : Plan I :=
  ⟨l,grow pool (Fintype.card I) (l.dst.sites ++ l.src.sites)⟩

def spansAll (t : Plan I) : Bool :=
  decide (∀ i, i ∈ extend t.first.src.sites t.links)

def searchPool (pool : List (Link I)) : Option (Plan I) :=
  (pool.map (fromRoot pool)).find? spansAll

variable {pool : List (Link I)} {G : I → I → Prop} {t : Plan I}

theorem searchPool_length (h : searchPool pool = some t) :
    t.rest.length ≤ Fintype.card I := by
  obtain ⟨l,_,he⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  subst t
  exact grow_length _ _ _

theorem searchPool_sound (hs : ∀ {i j}, G i j → G j i)
    (sound : ∀ l ∈ pool, Legal G l) (h : searchPool pool = some t) :
    Cover G t := by
  have ht : spansAll t = true := List.find?_some h
  unfold spansAll at ht
  have hf := of_decide_eq_true ht
  obtain ⟨l,hl,he⟩ := List.mem_map.mp (List.mem_of_find?_eq_some h)
  subst t
  refine ⟨hs,?_,hf⟩
  exact ⟨sound _ hl,List.Subset.refl _,grow_ready sound _ _⟩

theorem searchPool_complete (complete : ∀ l, Legal G l → l ∈ pool) (c : Cover G t) :
    ∃ u, searchPool pool = some u := by
  let l := t.first
  let S := l.dst.sites ++ l.src.sites
  let k := Fintype.card I
  have hs : Fintype.card I ≤ S.toFinset.card+k := Nat.le_add_left _ _
  have closed := grow_closed (pool := pool) hs
  have included := closed.bounds complete c.ready
    (List.Subset.trans (List.subset_append_right _ _) (subset_extend S _))
  have hv : spansAll (fromRoot pool l) := decide_eq_true (fun i => included (c.full i))
  have hl : l ∈ pool := complete l (c.ready.legal l (by simp [Plan.links,l]))
  cases he : searchPool pool with
  | some u => exact ⟨u,rfl⟩
  | none =>
    exact (List.find?_eq_none.mp he _ (List.mem_map_of_mem hl) hv).elim

def findCover (G : I → I → Prop) [DecidableRel G] (atoms : List I) : Option (Plan I) :=
  searchPool (legalLinks G atoms)

variable [DecidableRel G] {atoms : List I}

theorem findCover_sound (hs : ∀ {i j}, G i j → G j i) (h : findCover G atoms = some t) :
    Cover G t :=
  searchPool_sound hs (fun _ hl => legalLinks_sound hl) h

theorem findCover_complete (all : ∀ i, i ∈ atoms) (c : Cover G t) :
    ∃ u, findCover G atoms = some u :=
  searchPool_complete (fun _ hl => legalLinks_complete all hl) c

theorem findCover_length (h : findCover G atoms = some t) :
    t.rest.length ≤ Fintype.card I :=
  searchPool_length h

theorem findCover_none (hs : ∀ {i j}, G i j → G j i) (all : ∀ i, i ∈ atoms) :
    findCover G atoms = none ↔ ¬ ∃ t, Cover G t := by
  constructor
  · rintro h ⟨t,c⟩
    obtain ⟨u,hu⟩ := findCover_complete all c
    rw [h] at hu
    contradiction
  intro h
  cases he : findCover G atoms with
  | none => rfl
  | some t => exact (h ⟨t,findCover_sound hs he⟩).elim

assert_kernel_only searchPool_sound
assert_kernel_only searchPool_complete
assert_kernel_only findCover_sound
assert_kernel_only findCover_complete
assert_kernel_only findCover_length
assert_kernel_only findCover_none

end TetraStereo.Combinatorics.HexagonCage
