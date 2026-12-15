import TetraStereo.Combinatorics.UniversalOrbitGeometrySignTrace

/-!
# Extracting one signed obstruction

The pivot closure identifies a component connected to its opposite
sheet. A single predecessor search then recovers the steps. The
returned list is in reverse order and omits the terminal vertex,
which is always the true copy of the reported component.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
open UniversalStereo.Gauge Relation

variable {n : ℕ}

def moves (E : Edges n) : Arcs n := fun u v =>
  if u.2 = v.2 then (E v.1 u.1).1 else (E v.1 u.1).2

def cache (E : Edges n) : Edges n :=
  let table := Vector.ofFn fun i => Vector.ofFn fun j => E i j
  fun i j => table[i.val][j.val]

@[simp] theorem cache_eq (E : Edges n) : cache E = E := by
  funext i j
  simp [cache]

def closureTable (a : Arcs n) :=
  (literals n).foldl (sweep ops) (material fun i j => (a i j).toNat)

def start (a : Arcs n) : Option (Fin n) :=
  let t := closureTable a
  (List.finRange n).find? fun i => decide (0 < atCell t (i,false) (i,true))

theorem reach_iff (a : Arcs n) (i : Fin n) :
    0 < atCell (closureTable a) (i,false) (i,true) ↔
    ReflTransGen (fun u v => a u v = true) (i,false) (i,true) := by
  let D : Grid (Node n) ℕ := fun u v => (a u v).toNat
  have eq : Arc (fun t : ℕ => (t : ℝ)) 0 D = (fun u v => a u v = true) := by
    funext u v
    simp only [Arc,D]
    cases a u v <;> simp
  have h := close_iff (D := D) (ε := 0) ops_ok covers (i,false) (i,true)
  rw [eq] at h
  rw [closureTable,at_sweeps,at_material,← h]
  simp [Arc,D]

theorem start_some {a : Arcs n} {i : Fin n} (h : start a = some i) :
    ReflTransGen (fun u v => a u v = true) (i,false) (i,true) := by
  have pos := List.find?_some h
  exact (reach_iff a i).mp (of_decide_eq_true pos)

theorem start_complete {a : Arcs n} {i : Fin n}
    (h : ReflTransGen (fun u v => a u v = true) (i,false) (i,true)) :
    ∃ j, start a = some j := by
  apply Option.isSome_iff_exists.mp
  apply Option.isSome_iff_ne_none.mpr
  intro miss
  exact List.find?_eq_none.mp miss i (List.mem_finRange _) (decide_eq_true ((reach_iff a i).mpr h))

abbrev Report (n : ℕ) := Fin n × List (Node n)

def route (E : Edges n) : Option (Report n) :=
  let a := moves (cache E)
  (start a).bind fun i =>
    (state (layers a (i,false) (2*n)) (i,true)).map (Prod.mk i)

theorem route_some {E : Edges n} {t : Report n} (h : route E = some t) :
    Trace (moves E) (t.1,false) (t.1,true) t.2 ∧ t.2.length ≤ 2*n := by
  simp only [route,cache_eq,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
  obtain ⟨i,_,l,e,rfl⟩ := h
  exact trace_sound e

theorem route_iff (E : Edges n) :
    (route E).isSome = true ↔ ∃ i, ReflTransGen (fun u v => moves E u v = true) (i,false) (i,true) := by
  constructor
  · intro h
    obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,(route_some ht).1.path⟩
  rintro ⟨i,h⟩
  obtain ⟨j,hj⟩ := start_complete h
  obtain ⟨l,hl⟩ := trace_complete (start_some hj)
  simp [route,hj,hl]

assert_kernel_only cache_eq
assert_kernel_only reach_iff
assert_kernel_only start_some
assert_kernel_only start_complete
assert_kernel_only route_some
assert_kernel_only route_iff

private def triangle (odd : Bool) : Edges 3 := fun i j =>
  if j.val = (i.val+1)%3 then
    if i = 2 then (!odd,odd) else (false,true)
  else (false,false)

#guard ((route (triangle true)).map fun t => t.2.length) == some 3
#guard (route (triangle false)).isNone
#guard ((route (n := 1) (fun _ _ => (false,true))).map fun t => t.2.length) == some 1
#guard (route (n := 0) (fun _ _ => (true,true))).isNone

end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph
