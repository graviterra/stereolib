import TetraStereo.Combinatorics.UniversalGaugeTripodLattice

/-!
# A closed diamond-lattice walk with prescribed methyl attachment sites

A cell records its B site and the A site traversed on the way to the next B.
Each strand advances by (2,2,2) in lattice indices per seven cells, in
opposite directions. Two end cells connect the strands.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod.Ribbon

abbrev Cell := Index × Index

inductive Trace : Index → Index → List Cell → Prop
  | nil (p) : Trace p p []
  | step {p q u r cs} : Near p u → Near q u → Trace q r cs → Trace p r ((p,u)::cs)

def shift (d : Index) (c : Cell) : Cell := (d+c.1,d+c.2)

variable {p q u r : Index} {cs ds : List Cell}

theorem Trace.append (l : Trace p q cs) (rgt : Trace q r ds) : Trace p r (cs ++ ds) := by
  induction l with
  | nil => exact rgt
  | step x y _ ih => exact .step x y (ih rgt)

theorem near_shift (h : Near p u) (d : Index) : Near (d+p) (d+u) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,(add_assoc _ _ _).symm⟩

theorem Trace.translate (h : Trace p q cs) (d : Index) :
    Trace (d+p) (d+q) (cs.map (shift d)) := by
  induction h with
  | nil => exact .nil _
  | step x y _ ih => exact .step (near_shift x d) (near_shift y d) ih

def forward : List Cell :=
  [((0,0,0),(0,0,1)), ((0,0,1),(0,0,2)), ((0,0,2),(0,1,2)),
   ((0,1,2),(0,2,2)), ((0,2,2),(0,3,2)), ((0,3,2),(1,3,2)),
   ((1,3,2),(2,3,2))]

def backward : List Cell :=
  [((3,2,2),(3,3,2)), ((3,3,1),(3,3,1)), ((3,3,0),(3,3,0)),
   ((2,3,0),(2,3,0)), ((2,2,0),(2,2,0)), ((2,1,0),(2,1,0)),
   ((2,0,0),(2,0,0))]

theorem forward_trace : Trace 0 (2,2,2) forward := by
  refine .step (.step _ 2) (.self _) ?_
  refine .step (.step _ 2) (.self _) ?_
  refine .step (.step _ 1) (.self _) ?_
  refine .step (.step _ 1) (.self _) ?_
  refine .step (.step _ 1) (.self _) ?_
  refine .step (.step _ 0) (.self _) ?_
  exact .step (.step _ 0) (.step (2,2,2) 1) (.nil _)

theorem backward_trace : Trace (3,2,2) (1,0,0) backward := by
  refine .step (.step _ 1) (.step (3,3,1) 2) ?_
  refine .step (.self _) (.step (3,3,0) 2) ?_
  refine .step (.self _) (.step (2,3,0) 0) ?_
  refine .step (.self _) (.step (2,2,0) 1) ?_
  refine .step (.self _) (.step (2,1,0) 1) ?_
  refine .step (.self _) (.step (2,0,0) 1) ?_
  exact .step (.self _) (.step (1,0,0) 0) (.nil _)

def spine (i : ℕ) := coord 2 i
def side (i : ℕ) := spine i + e 0

def up : ℕ → List Cell
  | 0 => []
  | i+1 => up i ++ forward.map (shift (spine i))

def down : ℕ → List Cell
  | 0 => []
  | i+1 => backward.map (shift (spine i)) ++ down i

def cross (n : ℕ) : Cell := (spine n,side n)
def close : Cell := (side 0,side 0)
def loop (n : ℕ) := (up n ++ [cross n]) ++ (down n ++ [close])

theorem spine_succ (i : ℕ) : spine (i+1) = spine i + (2,2,2) := by
  simp [spine,coord,add_mul]

theorem up_trace (n : ℕ) : Trace (spine 0) (spine n) (up n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have t := forward_trace.translate (spine n)
    rw [add_zero,← spine_succ] at t
    exact ih.append t

theorem down_trace (n : ℕ) : Trace (side n) (side 0) (down n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have t := backward_trace.translate (spine n)
    have eq : side (n+1) = spine n + (3,2,2) := by rw [side,spine_succ,add_assoc]; rfl
    rw [← eq] at t
    exact t.append ih

theorem loop_trace (n : ℕ) : Trace (spine 0) (spine 0) (loop n) := by
  have endpt : Trace (spine n) (side n) [cross n] :=
    .step (.step _ 0) (.self _) (.nil _)
  have start : Trace (side 0) (spine 0) [close] :=
    .step (.self _) (.step _ 0) (.nil _)
  exact ((up_trace n).append endpt).append ((down_trace n).append start)

theorem length_loop (n : ℕ) : (loop n).length = 14*n+2 := by
  have h : (up n).length = 7*n ∧ (down n).length = 7*n := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih =>
      simp only [up,down,List.length_append,List.length_map,ih.1,ih.2,
        show forward.length = 7 from rfl,show backward.length = 7 from rfl]
      omega
  simp only [loop,List.length_append,h.1,h.2,List.length_singleton]
  omega

theorem spine_mem {i n : ℕ} (le : i ≤ n) : spine i ∈ (loop n).map Prod.fst := by
  have h : i < n → spine i ∈ (up n).map Prod.fst := by
    clear le
    induction n with
    | zero => omega
    | succ n ih =>
      intro lt
      rw [up,List.map_append,List.mem_append]
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with e|rfl
      · exact .inl (ih e)
      right
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨((0,0,0),(0,0,1)),
        List.mem_cons_self, rfl⟩,add_zero (spine i)⟩
  rw [loop,List.map_append,List.mem_append,List.map_append,List.mem_append]
  left
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · exact .inl (h lt)
  exact .inr List.mem_cons_self

assert_kernel_only forward_trace
assert_kernel_only backward_trace
assert_kernel_only loop_trace
assert_kernel_only length_loop
assert_kernel_only spine_mem
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod.Ribbon
