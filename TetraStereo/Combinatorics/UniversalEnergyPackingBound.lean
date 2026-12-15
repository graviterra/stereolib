import TetraStereo.Combinatorics.UniversalEnergyPacking

/-!
# Bounding the number of links in a fixed open neighborhood

Follow overlapping ε-balls along a continuous path, then choose a
shortest sequence of centres. Two nonconsecutive centres must have
distance at least 2ε, or the intermediate vertices can be deleted.
Every second vertex therefore belongs to a packing. If at most N
points can be packed, fewer than 2N links suffice. To obtain a single
fixed-size query, repeat the last vertex as needed.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Metric Filter Topology

variable {X : Type} [MetricSpace X] {K : Set X} {ε : ℝ} {x y : X} {N : ℕ}

/-- Use natural indices and a constant tail internally so that deleting
an interval or padding the sequence requires no dependent casts. -/
private def Route (K : Set X) (ε : ℝ) (x y : X) (n : ℕ) (p : ℕ → X) :=
  p 0 = x ∧ (∀ i, n ≤ i → p i = y) ∧ (∀ i, p i ∈ K) ∧
    ∀ i, dist (p i) (p (i+1)) < 2*ε

private theorem extend_route {z : X} (he : 0 < ε)
    (h : ∃ n p, Route K ε x y n p) (hz : z ∈ K) (hd : dist y z < 2*ε) :
    ∃ n p, Route K ε x z n p := by
  obtain ⟨n,p,hx,hy,hk,hs⟩ := h
  refine ⟨n+1,fun i => if i ≤ n then p i else z,?_,?_,?_,?_⟩
  · simpa only [Nat.zero_le,if_true]
  · intro i hi
    exact if_neg (by omega)
  · intro i
    dsimp only
    split
    · exact hk _
    exact hz
  · intro i
    dsimp only
    rcases lt_trichotomy i n with hlt|rfl|hgt
    · rw [if_pos hlt.le,if_pos (Nat.succ_le_of_lt hlt)]
      exact hs i
    · rw [if_pos le_rfl,if_neg (Nat.not_succ_le_self _),hy _ le_rfl]
      exact hd
    · rw [if_neg (not_le.mpr hgt),if_neg (show ¬ i+1 ≤ n by omega),dist_self]
      exact mul_pos zero_lt_two he

/-- A path in the union of open balls induces a finite sequence of
overlapping balls between its endpoints, without a bound yet. -/
private theorem route_of_path (hx : x ∈ K) (hy : y ∈ K) (he : 0 < ε)
    (h : JoinedIn {z | ∃ w ∈ K, dist z w < ε} x y) :
    ∃ n p, Route K ε x y n p := by
  obtain ⟨γ,hγ⟩ := h
  let R (u : X) := ∀ w ∈ K, dist u w < ε → ∃ n p, Route K ε x w n p
  have start : R x := by
    intro w hw hd
    have init : ∃ n p, Route K ε x x n p :=
      ⟨0,fun _ => x,rfl,fun _ _ => rfl,fun _ => hx,fun i => by
        rw [dist_self]; exact mul_pos zero_lt_two he⟩
    exact extend_route he init hw (by linarith only [hd,he])
  have shift {u v w : X} (hw : w ∈ K) (hu : dist u w < ε) (hv : dist v w < ε) :
      R u → R v := by
    intro hu' a ha hd
    apply extend_route he (hu' w hw hu) ha
    rw [two_mul]
    exact (dist_triangle_left w a v).trans_lt (add_lt_add hv hd)
  suffices R x → R y from this start y hy (by rwa [dist_self])
  refine (isPreconnected_range γ.continuous).induction₂' (fun u v => R u → R v) ?_
    (fun _ _ _ _ _ _ huv hvw => hvw ∘ huv) ⟨0,γ.source⟩ ⟨1,γ.target⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨w,hw,hd⟩ := hγ t
  filter_upwards [mem_nhdsWithin_of_mem_nhds
    (isOpen_ball.mem_nhds (show γ t ∈ ball w ε from hd))] with v hv
  exact ⟨shift hw hd hv,shift hw hv hd⟩

private theorem shortcut {p : ℕ → X} {n : ℕ} (h : Route K ε x y n p)
    {i j : ℕ} (hij : i+1 < j) (hj : j ≤ n) (hd : dist (p i) (p j) < 2*ε) :
    ∃ m < n, ∃ q, Route K ε x y m q := by
  obtain ⟨hx,hy,hk,hs⟩ := h
  let d := j - (i+1)
  refine ⟨n-d,by omega,fun k => if k ≤ i then p k else p (k+d),?_,?_,?_,?_⟩
  · simpa only [Nat.zero_le,if_true]
  · intro k hk'
    dsimp only
    rw [if_neg (show ¬ k ≤ i by omega)]
    exact hy _ (by omega)
  · intro k
    dsimp only
    split <;> exact hk _
  · intro k
    dsimp only
    rcases lt_trichotomy k i with hlt|rfl|hgt
    · rw [if_pos hlt.le,if_pos (Nat.succ_le_of_lt hlt)]
      exact hs k
    · rw [if_pos le_rfl,if_neg (Nat.not_succ_le_self _),show k+1+d = j by omega]
      exact hd
    · rw [if_neg (not_le.mpr hgt),if_neg (show ¬ k+1 ≤ i by omega),show k+1+d = k+d+1 by omega]
      exact hs _

/-- In a shortest route, the even-numbered vertices form a packing. -/
private theorem short_route (h : ∃ n p, Route K ε x y n p)
    (hn : ¬ Packing K ε (N+1)) : ∃ n < 2*N, ∃ p, Route K ε x y n p := by
  classical
  let n := Nat.find h
  obtain ⟨p,hp⟩ := Nat.find_spec h
  refine ⟨n,?_,p,hp⟩
  by_contra! hlong
  have far {i j : ℕ} (hij : i+1 < j) (hj : j ≤ n) : 2*ε ≤ dist (p i) (p j) := by
    by_contra! hd
    obtain ⟨m,hm,hq⟩ := shortcut hp hij hj hd
    exact Nat.find_min h hm hq
  apply hn
  refine ⟨fun i => p (2*i.val),fun i => hp.2.2.1 _,?_⟩
  intro i j hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · exact far (by omega) (by omega)
  rw [dist_comm]
  exact far (by omega) (by omega)

private theorem Route.finite {n m : ℕ} {p : ℕ → X} (h : Route K ε x y n p)
    (hm : n ≤ m) : Centres K ε x y m (fun i => p i.val) :=
  ⟨h.1,h.2.1 _ hm,fun i => h.2.2.1 i.val,fun i => h.2.2.2 i.val⟩

theorem short_centres (hx : x ∈ K) (hy : y ∈ K) (he : 0 < ε)
    (hn : ¬ Packing K ε (N+1)) (h : JoinedIn {z | ∃ w ∈ K, dist z w < ε} x y) :
    ∃ n < 2*N, ∃ p, Centres K ε x y n p := by
  obtain ⟨n,hn,p,hp⟩ := short_route (route_of_path hx hy he h) hn
  exact ⟨n,hn,_,hp.finite le_rfl⟩

section Normed

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {K : Set X} {x y : X}

/-- A single fixed-length test quantifying only allowed configurations
and comparing distances between consecutive centres suffices. -/
theorem path_near_iff_centres (hx : x ∈ K) (hy : y ∈ K) (he : 0 < ε)
    (hn : ¬ Packing K ε (N+1)) :
    JoinedIn {z | ∃ w ∈ K, dist z w < ε} x y ↔ ∃ p, Centres K ε x y (2*N) p := by
  constructor
  · intro h
    obtain ⟨n,hn,p,hp⟩ := short_route (route_of_path hx hy he h) hn
    exact ⟨_,hp.finite hn.le⟩
  · rintro ⟨p,hp⟩
    exact (hp.chain he).joinedIn

theorem path_near_iff_bounded (hx : x ∈ K) (hy : y ∈ K) (he : 0 < ε)
    (hn : ¬ Packing K ε (N+1)) :
    JoinedIn {z | ∃ w ∈ K, dist z w < ε} x y ↔
      ∃ n ≤ 2*N, ∃ p, Chain {z | ∃ w ∈ K, dist z w < ε} x y n p := by
  constructor
  · intro h
    obtain ⟨n,hn,p,hp⟩ := short_centres hx hy he hn h
    exact ⟨n,hn.le,p,hp.chain he⟩
  · rintro ⟨n,_,p,hp⟩
    exact hp.joinedIn

end Normed

assert_kernel_only short_centres
assert_kernel_only path_near_iff_centres
assert_kernel_only path_near_iff_bounded

end TetraStereo.Combinatorics.Universal.Energy
