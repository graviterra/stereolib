import TetraStereo.Combinatorics.UniversalMolFluxDepthRingSlide
import TetraStereo.Combinatorics.UniversalMolFluxDepthRingOrder

/-!
# Distances and connected components under adjacent sign exchanges

The full cyclic move graph is two copies of the graph of four
indistinguishable marks on a path. The common interior sign selects
the copy. Sorting the positions gives the exact distance within it.

A route visits admissible records after every move. Its length counts
discrete sign exchanges. This is a combinatorial graph, with no
assumption of a continuous path of conformations between records.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip

variable {n : ℕ}

inductive Route : Record n → Record n → ℕ → Prop where
  | nil (x) : Route x x 0
  | cons {x y z m} : Turn x y → Route y z m → Route x z (m+1)

def ranked (x : Record n) := (Token.setEquiv (width n) 4).symm x.2

def place (b : Bool) (u : Token.State (width n) 4) : Record n :=
  (b,Token.setEquiv (width n) 4 u)

@[simp] theorem ranked_place (b : Bool) (u : Token.State (width n) 4) :
    ranked (place b u) = u := (Token.setEquiv _ _).symm_apply_apply _

@[simp] theorem place_ranked (x : Record n) : place x.1 (ranked x) = x :=
  Prod.ext rfl ((Token.setEquiv _ _).apply_symm_apply _)

theorem turn_step (x y : Record n) (hn : 3 ≤ n) :
    Turn x y ↔ x.1 = y.1 ∧ Token.Step (ranked x) (ranked y) := by
  rw [turn_iff x y hn,Token.step_iff]
  simp only [ranked,Token.toSet_inv]

private theorem walk_place (hn : 3 ≤ n) (b : Bool) {u v : Token.State (width n) 4} {m : ℕ}
    (p : Token.Walk u v m) : Route (place b u) (place b v) m := by
  induction p with
  | nil => exact .nil _
  | cons s _ ih =>
    apply Route.cons _ ih
    exact (turn_step _ _ hn).mpr ⟨rfl,by simpa only [ranked_place] using s⟩

theorem route_iff (x y : Record n) (hn : 3 ≤ n) (m : ℕ) :
    Route x y m ↔ x.1 = y.1 ∧ Token.Walk (ranked x) (ranked y) m := by
  constructor
  · intro p
    induction p with
    | nil => exact ⟨rfl,.nil _⟩
    | cons t _ ih =>
      obtain ⟨same,s⟩ := (turn_step _ _ hn).mp t
      exact ⟨same.trans ih.1,.cons s ih.2⟩
  · rintro ⟨same,w⟩
    have p := walk_place hn x.1 w
    rw [place_ranked,same,place_ranked] at p
    exact p

theorem Route.reverse {x y : Record n} {m : ℕ} (p : Route x y m) (hn : 3 ≤ n) :
    Route y x m := by
  obtain ⟨same,w⟩ := (route_iff x y hn m).mp p
  exact (route_iff y x hn m).mpr ⟨same.symm,w.reverse⟩

/-- The four displacement costs are meaningful as a distance within
one orientation class. Opposite orientations have no route. -/
def distance (x y : Record n) := Token.dist (ranked x) (ranked y)

theorem shortest (x y : Record n) (hn : 3 ≤ n) (same : x.1 = y.1) :
    Route x y (distance x y) :=
  (route_iff x y hn _).mpr ⟨same,Token.shortest ..⟩

theorem Route.lower {x y : Record n} {m : ℕ} (p : Route x y m) (hn : 3 ≤ n) :
    distance x y ≤ m := ((route_iff x y hn m).mp p).2.lower

theorem least (x y : Record n) (hn : 3 ≤ n) (same : x.1 = y.1) :
    IsLeast {m | Route x y m} (distance x y) :=
  ⟨shortest x y hn same,fun _ p => Route.lower p hn⟩

theorem reachable_iff (x y : Record n) (hn : 3 ≤ n) :
    (∃ m, Route x y m) ↔ x.1 = y.1 := by
  constructor
  · rintro ⟨m,p⟩
    exact ((route_iff x y hn m).mp p).1
  exact fun h => ⟨_,shortest x y hn h⟩

/-- Give a representative of each class. -/
def first (n : ℕ) (b : Bool) : Record n :=
  place b (Token.left (by unfold width; omega))

def last (n : ℕ) (b : Bool) : Record n :=
  place b (Token.right (by unfold width; omega))

theorem two_classes (hn : 3 ≤ n) :
    (∀ x : Record n, ∃! b : Bool, ∃ m, Route x (first n b) m) ∧
      ¬ ∃ m, Route (first n false) (first n true) m := by
  constructor
  · intro x
    exact ⟨x.1,(reachable_iff _ _ hn).mpr rfl,
      fun b h => ((reachable_iff x (first n b) hn).mp h).symm⟩
  exact fun p => Bool.false_ne_true ((reachable_iff _ _ hn).mp p)

theorem component_card (x : Record n) (hn : 3 ≤ n) :
    Nat.card {y : Record n // ∃ m, Route x y m} = Nat.choose (width n) 4 := by
  let e : {y : Record n // ∃ m, Route x y m} ≃
      {s : Finset (Fin (width n)) // s.card = 4} :=
    { toFun := fun y => y.val.2
      invFun := fun s => ⟨(x.1,s),(reachable_iff _ _ hn).mpr rfl⟩
      left_inv := fun y => Subtype.ext (Prod.ext ((reachable_iff x y.val hn).mp y.property) rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_finset_len,Fintype.card_fin]

theorem distance_le (x y : Record n) : distance x y ≤ 4*(2*n+1) := by
  have h := Token.dist_bound (ranked x) (ranked y)
  rw [show width n - 4 = 2*n+1 by unfold width; omega] at h
  exact h

theorem extreme_distance (n : ℕ) (b : Bool) :
    distance (first n b) (last n b) = 4*(2*n+1) := by
  rw [distance,first,last,ranked_place,ranked_place,Token.extremes]
  unfold width
  omega

/-- The diameter is attained in each of the two components. -/
theorem diameter (hn : 3 ≤ n) :
    (∀ x y : Record n, x.1 = y.1 → ∃ m ≤ 4*(2*n+1), Route x y m) ∧
    (∀ b : Bool, IsLeast {m | Route (first n b) (last n b) m} (4*(2*n+1))) := by
  refine ⟨fun x y h => ⟨_,distance_le x y,shortest x y hn h⟩,fun b => ?_⟩
  rw [← extreme_distance n b]
  exact least _ _ hn rfl

theorem diameter_22 :
    (∀ x : Record 5, Nat.card {y : Record 5 // ∃ m, Route x y m} = 1365) ∧
    (∀ x y : Record 5, x.1 = y.1 → ∃ m ≤ 44, Route x y m) ∧
    (∀ b : Bool, IsLeast {m | Route (first 5 b) (last 5 b) m} 44) := by
  refine ⟨fun x => ?_,diameter (n := 5) (by decide)⟩
  rw [component_card x (by decide)]
  decide

/-- A neighbouring slide always changes the remaining distance by one.
Moving away costs two moves relative to the shortest possible route. -/
theorem turn_distance {x y : Record n} (hn : 3 ≤ n) (h : Turn x y) (z : Record n) :
    distance x z = distance y z + 1 ∨ distance y z = distance x z + 1 := by
  obtain ⟨i,one,fixed⟩ := ((turn_step x y hn).mp h).2
  let f (a : Record n) (j : Fin 4) :=
    Nat.dist ((ranked a).mark j).val ((ranked z).mark j).val
  have eq : (∑ j ∈ Finset.univ.erase i, f x j) = ∑ j ∈ Finset.univ.erase i, f y j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp only [f,fixed j (Finset.mem_erase.mp hj).1]
  have split (a : Record n) :
      distance a z = f a i + ∑ j ∈ Finset.univ.erase i, f a j :=
    (Finset.add_sum_erase _ (f a) (Finset.mem_univ i)).symm
  rw [split x,split y,eq]
  unfold f
  unfold Nat.dist at *
  omega

private theorem exit_exists (x : Record n) (hn : 3 ≤ n) : ∃ y, Turn x y := by
  by_contra absent
  have stuck (y : Record n) (same : x.1 = y.1) : x = y := by
    obtain ⟨m,p⟩ := (reachable_iff _ _ hn).mpr same
    cases p with
    | nil => rfl
    | cons t _ => exact (absent ⟨_,t⟩).elim
  have eq := (stuck (first n x.1) rfl).symm.trans (stuck (last n x.1) rfl)
  have d := extreme_distance n x.1
  rw [eq] at d
  simp [distance,Token.dist] at d

private theorem add_pairs {x y : Record n} {m : ℕ} (hn : 3 ≤ n)
    (p : Route x y m) (r : ℕ) : Route x y (m + 2*r) := by
  obtain ⟨z,t⟩ := exit_exists x hn
  have back : Turn z x := by
    obtain ⟨same,s⟩ := (turn_step x z hn).mp t
    exact (turn_step z x hn).mpr ⟨same.symm,s.symm⟩
  induction r with
  | zero => simpa using p
  | succ r ih =>
    rw [show m + 2*(r+1) = m+2*r+1+1 by omega]
    exact .cons t (.cons back ih)

/-- Complete set of attainable route lengths. Zero detours gives the
minimum. Every extra pair of moves can be spent at the initial vertex. -/
theorem length_iff (x y : Record n) (hn : 3 ≤ n) (m : ℕ) :
    Route x y m ↔ x.1 = y.1 ∧ ∃ r : ℕ, m = distance x y + 2*r := by
  constructor
  · intro p
    induction p with
    | nil => exact ⟨rfl,0,by simp [distance,Token.dist]⟩
    | @cons x z y k t _ ih =>
      obtain ⟨same,r,len⟩ := ih
      refine ⟨(direction hn t).trans same,?_⟩
      rcases turn_distance hn t y with h | h
      · exact ⟨r,by omega⟩
      · exact ⟨r+1,by omega⟩
  · rintro ⟨same,r,rfl⟩
    exact add_pairs hn (shortest x y hn same) r

assert_kernel_only turn_distance
assert_kernel_only length_iff

/-- Passing through w adds no moves to a shortest route from x to y. -/
def Via (x w y : Record n) :=
  ∃ p q, Route x w p ∧ Route w y q ∧ p + q = distance x y

private def between (a u b : ℕ) : Prop :=
  (a ≤ u ∧ u ≤ b) ∨ (b ≤ u ∧ u ≤ a)

private theorem geodesic (x w y : Record n) :
    distance x y = distance x w + distance w y ↔ ∀ i,
      between ((ranked x).mark i).val ((ranked w).mark i).val ((ranked y).mark i).val := by
  unfold distance Token.dist
  rw [← Finset.sum_add_distrib,Finset.sum_eq_sum_iff_of_le
    (fun i _ => Nat.dist.triangle_inequality ..)]
  simp only [Finset.mem_univ,forall_const]
  apply forall_congr'
  intro i
  unfold Nat.dist between
  omega

private theorem via_iff (hn : 3 ≤ n) (x w y : Record n) :
    Via x w y ↔ x.1 = w.1 ∧ w.1 = y.1 ∧ ∀ i,
      between ((ranked x).mark i).val ((ranked w).mark i).val ((ranked y).mark i).val := by
  rw [← geodesic]
  constructor
  · rintro ⟨p,q,a,b,e⟩
    refine ⟨(reachable_iff _ _ hn).mp ⟨_,a⟩,(reachable_iff _ _ hn).mp ⟨_,b⟩,?_⟩
    have tri : distance x y ≤ distance x w + distance w y := Token.triangle ..
    have := a.lower hn
    have := b.lower hn
    omega
  · rintro ⟨a,b,e⟩
    exact ⟨_,_,shortest _ _ hn a,shortest _ _ hn b,e.symm⟩

private def middle (a b c : ℕ) := max (min a b) (min (max a b) c)

private theorem central (a b c u : ℕ) :
    (between a u b ∧ between b u c ∧ between c u a) ↔ u = middle a b c := by
  unfold between middle
  omega

/-- Take the median separately for each of the four ordered marks.
Strict monotonicity ensures that the marks remain distinct. -/
def median (x y z : Record n) : Record n :=
  place x.1
    ⟨fun i => ⟨middle ((ranked x).mark i).val ((ranked y).mark i).val
      ((ranked z).mark i).val, by unfold middle; omega⟩,by
        intro i j h
        have := (ranked x).strict h
        have := (ranked y).strict h
        have := (ranked z).strict h
        simp only [Fin.lt_def,middle]
        omega⟩

/-- Each component is a median graph. There is a unique record through
which shortest routes can be chosen for all three pairs simultaneously. -/
theorem median_iff (hn : 3 ≤ n) (x y z w : Record n) (a : x.1 = y.1) (b : y.1 = z.1) :
    (Via x w y ∧ Via y w z ∧ Via z w x) ↔ w = median x y z := by
  simp only [via_iff hn]
  constructor
  · rintro ⟨⟨e,_,xy⟩,⟨_,_,yz⟩,⟨_,_,zx⟩⟩
    have eq : ranked w = ranked (median x y z) := by
      rw [median,ranked_place]
      apply Token.State.ext
      funext i
      exact Fin.ext ((central _ _ _ _).mp ⟨xy i,yz i,zx i⟩)
    exact Prod.ext e.symm ((Token.setEquiv _ _).symm.injective eq)
  · rintro rfl
    have h (i : Fin 4) := (central ((ranked x).mark i).val ((ranked y).mark i).val
      ((ranked z).mark i).val _).mpr rfl
    simp only [median,ranked_place]
    exact ⟨⟨rfl,a,fun i => (h i).1⟩,⟨a.symm,a.trans b,fun i => (h i).2.1⟩,
      ⟨(a.trans b).symm,rfl,fun i => (h i).2.2⟩⟩

assert_kernel_only median_iff

assert_kernel_only ranked_place
assert_kernel_only place_ranked
assert_kernel_only turn_step
assert_kernel_only route_iff
assert_kernel_only Route.reverse
assert_kernel_only shortest
assert_kernel_only Route.lower
assert_kernel_only least
assert_kernel_only reachable_iff
assert_kernel_only two_classes
assert_kernel_only component_card
assert_kernel_only distance_le
assert_kernel_only extreme_distance
assert_kernel_only diameter
assert_kernel_only diameter_22

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip
