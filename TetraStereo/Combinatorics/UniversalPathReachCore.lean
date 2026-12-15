import TetraStereo.Combinatorics.UniversalPathReachCount

/-!
# A connected dominating set of solid stars

The union of two neighboring closed stars is completely measured at
radius three. Consecutive unions overlap in a whole closed star. A
single nonflat tetrahedron in each such overlap propagates every pair
across a chain, without any sign readings. Pendant sites do not need
their own usable star.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Reach

open HexagonStrip Atlas.Height
variable {I : Type} {E : I → I → Prop} {p q : I → V} {a b c d : I}

def Star (E : I → I → Prop) (a b : I) := a = b ∨ E a b

theorem star_sym (sym : ∀ x y, E x y → E y x) (h : Star E a b) : Star E b a :=
  h.elim (fun eq => .inl eq.symm) (fun e => .inr (sym _ _ e))

private def Route (E : I → I → Prop) (k : ℕ) (x y : I) :=
  ∃ m : ℕ, m ≤ k ∧ ∃ w : ℕ → I, Walk E w m ∧ w 0 = x ∧ w m = y

private theorem next {k : ℕ} (r : Route E k a b) (s : Star E b c) : Route E (k+1) a c := by
  obtain ⟨m,le,w,walk,rfl,rfl⟩ := r
  rcases s with rfl | e
  · exact ⟨m,by omega,w,walk,rfl,rfl⟩
  refine ⟨m+1,by omega,fun t => if t ≤ m then w t else c,?_,by simp,by simp⟩
  intro t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with h | rfl
  · simp only [if_pos h.le,if_pos (show t+1 ≤ m from h)]
    exact walk t h
  simpa using e

theorem near_three (x : Star E a b) (y : Star E b c) (z : Star E c d) :
    Near E 3 a d := by
  have start : Route E 0 a a :=
    ⟨0,le_rfl,fun _ => a,fun _ h => (Nat.not_lt_zero _ h).elim,rfl,rfl⟩
  obtain ⟨m,le,w,walk,ends⟩ := next (next (next start x) y) z
  exact ⟨m,le,w,walk,.inl ends⟩

def StarRank (E : I → I → Prop) (p : I → V) (b : I) :=
  ∃ i j k l, Solid p i j k l ∧ ∀ z ∈ [i,j,k,l], Star E b z

def Cross (E : I → I → Prop) (p q : I → V) (a b : I) :=
  ∀ x, Star E a x → ∀ y, Star E b y → Same p q x y

theorem star_pair (sym : ∀ x y, E x y → E y x) (read : Reads3 E p q)
    (edge : Star E a b) : Cross E p q a b :=
  fun _ left _ right => read _ _ (near_three (star_sym sym left) edge right)

theorem star_chain (sym : ∀ x y, E x y → E y x) (read : Reads3 E p q)
    (rank : StarRank E p b) (left : Cross E p q a b)
    (right : Cross E p q b c) : Cross E p q a c := by
  intro x hx y hy
  obtain ⟨i,j,k,l,solid,inside⟩ := rank
  apply rule p q x y i j k l solid
  · exact fun u hu z hz => star_pair sym read (.inl rfl) u (inside _ hu) z (inside _ hz)
  · exact fun u hu => left x hx u (inside _ hu)
  exact fun u hu => same_sym p q _ _ (right u (inside _ hu) y hy)

def Dominates (E : I → I → Prop) (core : Set I) :=
  ∀ x, ∃ a ∈ core, Star E a x

def ConnectedOn (E : I → I → Prop) (core : Set I) :=
  ∀ a ∈ core, ∀ b ∈ core, ∃ (m : ℕ) (v : ℕ → I),
    Walk E v m ∧ (∀ i ≤ m, v i ∈ core) ∧ v 0 = a ∧ v m = b

theorem core_table {core : Set I} (sym : ∀ x y, E x y → E y x)
    (dom : Dominates E core) (conn : ConnectedOn E core)
    (rank : ∀ z ∈ core, StarRank E p z) (read : Reads3 E p q) : table p = table q := by
  funext x y
  obtain ⟨a,ha,left⟩ := dom x
  obtain ⟨b,hb,right⟩ := dom y
  obtain ⟨m,v,walk,nodes,rfl,rfl⟩ := conn a ha b hb
  have along (i : ℕ) (hi : i ≤ m) : Cross E p q (v 0) (v i) := by
    induction i with
    | zero => exact star_pair sym read (.inl rfl)
    | succ i ih =>
      have lt : i < m := hi
      exact star_chain sym read (rank _ (nodes i lt.le)) (ih lt.le)
        (star_pair sym read (.inr (walk i lt)))
  exact along m le_rfl x left y right

theorem core_unique {core : Set I} (sym : ∀ x y, E x y → E y x)
    (dom : Dominates E core) (conn : ConnectedOn E core)
    (rank : ∀ z ∈ core, StarRank E p z) : Subsingleton (ThirdTables E p) := by
  constructor
  rintro ⟨_,q,hq,rfl⟩ ⟨_,w,hw,rfl⟩
  exact Subtype.ext ((core_table sym dom conn rank hq).symm.trans (core_table sym dom conn rank hw))

assert_kernel_only near_three
assert_kernel_only star_pair
assert_kernel_only star_chain
assert_kernel_only core_table
assert_kernel_only core_unique
end TetraStereo.Combinatorics.UniversalStereo.Path.Reach
