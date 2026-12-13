import Mathlib.Data.Set.Finite.Range
import TetraStereo.Combinatorics.DiamondContact
import TetraStereo.Combinatorics.DiamondShuffle

/-! # The sharp clearance thresholds for hydrogenated diamond subsets

A carbon occupies each member of a subset of the two layers. Every edge
to a vacant site carries one H. We compare only H atoms on *different*
carbons. The Gram value is three times squared distance in pm².

At 106968 the weak condition excludes exactly the shared vacancies.
The strict condition forces every chair to close. For connected sets
this gives a slab box, which in turn guarantees the bound 185816.
-/

namespace TetraStereo.Combinatorics.DiamondClearance

open DiamondContact
open DiamondShuffle (step dir Chairs Connected edge_step)
open DiamondConvex (Slab Edge box Between)

/-- The hydrogen on the edge from an occupied parent to a vacant site. -/
def Cap (S : Set Point) (p r : Point) : Prop :=
  p ∈ S ∧ site r ∧ r ∉ S ∧ edge p r

/-- All pairs of hydrogen sites with distinct parents meet this test. -/
def Clearance (S : Set Point) (test : ℤ → Prop) : Prop :=
  ∀ ⦃p q r t⦄, Cap S p r → Cap S q t → p ≠ q →
    test (gram (hydrogen p r - hydrogen q t))

/-- Each vacant site has at most one occupied neighbour. -/
def Unshared (S : Set Point) : Prop :=
  ∀ ⦃p q r⦄, Cap S p r → Cap S q r → p = q

variable {S : Set Point} {p q r t : Point}

private theorem edge_rev (e : edge p r) : edge r p := by
  obtain ⟨i, hi⟩ := e
  exact ⟨i, hi.symm⟩

/-- No connectedness is needed at the weak cutoff. -/
theorem clearance_iff_unshared (hs : ∀ x ∈ S, site x) :
    Clearance S (106968 ≤ ·) ↔ Unshared S := by
  constructor
  · intro h p q r a b
    by_contra ne
    have d := h a b ne
    rw [one_gap (hs _ a.1) (hs _ b.1) a.2.1 a.2.2.2 b.2.2.2 ne] at d
    omega
  · intro h p q r t a b ne
    obtain ⟨hp, hr, nr, pr⟩ := a
    obtain ⟨hq, ht, nt, qt⟩ := b
    have c := contact (hs p hp) (hs q hq) hr ht pr qt ne
      (fun e => nr (e.symm ▸ hq)) (fun e => nt (e ▸ hp))
      (fun e => ne (h ⟨hp, hr, nr, pr⟩ ⟨hq, hr, nr, edge_rev e⟩))
      (fun e => ne (h ⟨hp, ht, nt, e⟩ ⟨hq, ht, nt, qt⟩))
    by_cases e : edge r t
    · have := c.2 e
      omega
    · exact le_trans (by decide : (106968 : ℤ) ≤ 185816)
        (not_lt.mp (mt c.1.mp e))

private theorem fill (hs : ∀ x ∈ S, site x) (h : Clearance S (106968 < ·))
    (hp : p ∈ S) (hq : q ∈ S) (hr : site r) (ht : site t)
    {i j k : Fin 4} (a : r - p = axis i) (b : r - t = axis j) (c : q - t = axis k)
    (ij : i ≠ j) (kj : k ≠ j) (ik : i ≠ k) : r ∈ S ∧ t ∈ S := by
  have u := (clearance_iff_unshared hs).mp (fun _ _ _ _ x y ne => (h x y ne).le)
  have pt : p ≠ t := by
    rintro rfl
    have := congrFun (a.symm.trans b) i
    simp [axis, ij] at this
  have rq : r ≠ q := by
    rintro rfl
    have := congrFun (c.symm.trans b) k
    simp [axis, kj] at this
  have pq : p ≠ q := by
    rintro rfl
    have ha := congrArg level a
    have hb := congrArg level b
    have hc := congrArg level c
    simp only [level, Pi.sub_apply, Finset.sum_sub_distrib, axis, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at ha hb hc
    omega
  have pr : edge p r := ⟨i, Or.inr a⟩
  have qt : edge q t := ⟨k, Or.inl c⟩
  have rt : edge r t := ⟨j, Or.inl b⟩
  by_cases x : r ∈ S
  · refine ⟨x, ?_⟩
    by_contra y
    exact rq (u ⟨x, ht, y, rt⟩ ⟨hq, ht, y, qt⟩)
  by_cases y : t ∈ S
  · exact (pt (u ⟨hp, hr, x, pr⟩ ⟨y, hr, x, edge_rev rt⟩)).elim
  have bad := h ⟨hp, hr, x, pr⟩ ⟨hq, ht, y, qt⟩ pq
  rw [two_gap a b c ij kj, if_neg ik] at bad
  omega

private theorem up (x : Point) (i : Fin 4) : step x 1 i - x = axis i := by
  funext j
  simp [step, axis]

private theorem down (x : Point) (i : Fin 4) : x - step x (-1) i = axis i := by
  funext j
  by_cases e : j = i <;> simp [step, axis, e]

private theorem level_step (x : Point) (s : ℤ) (i : Fin 4) :
    level (step x s i) = level x + s := by
  simp [step, level, Finset.sum_add_distrib]

/-- If a half-chair is occupied, the opposite half cannot have one
missing vertex (a shared vacancy) or two (a contact at the cutoff). -/
theorem chairs_of_gt (hs : ∀ x ∈ S, site x) (h : Clearance S (106968 < ·)) :
    Chairs S := by
  intro x s a b c sign ab bc ac hx ha _ hy
  have hr : site (step x s c) := by simpa [site, level_step] using hs _ ha
  have ht : site (step (step x s c) (-s) b) := by
    simpa [site, level_step] using hs _ hx
  rw [show step (step (step x s a) (-s) b) s c =
      step (step (step x s c) (-s) b) s a by
    funext j
    simp only [step]
    omega] at hy
  rcases sign with rfl | rfl
  · exact fill hs h hx hy hr ht (up _ c) (down _ b) (up _ a) bc.symm ab ac.symm
  · simp only [neg_neg] at hy ht ⊢
    exact (fill hs h hy hx ht hr (down _ a) (up _ b) (down _ c) ab bc.symm ac).symm

/-- The strict cutoff forces the slab box, even for infinite sets. -/
theorem eq_box_of_gt (hs : ∀ x ∈ S, site x) (hc : Connected S)
    (h : Clearance S (106968 < ·)) : S = box S := by
  by_cases hn : S.Nonempty
  · exact (chairs_of_gt hs h).eq_box hs hc hn
  exact Set.Subset.antisymm (fun x hx => (hn ⟨x, hx⟩).elim) fun x hx => by
    obtain ⟨y, hy, _⟩ := (hx.2 0).1
    exact (hn ⟨y, hy⟩).elim

private theorem prescribe (hp : site p) (hr : site r) (pr : edge p r) :
    (∃ i, r = step p (dir p) i) ∧ dir r = -dir p := by
  apply edge_step
  obtain ⟨i, e⟩ := pr
  refine ⟨hp, hr, i, ?_, ?_⟩
  · rcases e with e | e <;> have := congrFun e i <;> simp [axis] at this <;> omega
  · intro j hj
    rcases e with e | e <;> have := congrFun e j <;> simp [axis, hj] at this <;> omega

/-- The first step of a nonbacktracking two- or three-edge path lies
between its endpoints. This includes a repeated outer direction. -/
private theorem first_between (hp : site p) (hr : site r) (ht : site t) (hq : site q)
    (pr : edge p r) (rt : edge r t) (tq : t = q ∨ edge t q) (pt : p ≠ t) :
    Between p r q := by
  obtain ⟨⟨i, a⟩, da⟩ := prescribe hp hr pr
  obtain ⟨⟨j, b⟩, db⟩ := prescribe hr ht rt
  rw [da] at b db
  rw [neg_neg] at db
  have ij : i ≠ j := by
    rintro rfl
    apply pt
    rw [b, a]
    funext l
    by_cases e : l = i <;> simp [step, e]
  intro l
  by_cases e : l = i
  · subst l
    have ri : r i = p i + dir p := by rw [a]; simp [step]
    have ti : t i = r i := by rw [b]; simp [step, ij]
    rcases tq with e | tq
    · subst q
      omega
    · obtain ⟨⟨k, c⟩, _⟩ := prescribe ht hq tq
      rw [db] at c
      rw [c]
      simp only [step]
      split <;> omega
  · have : r l = p l := by rw [a]; simp [step, e]
    omega

private theorem no_gap (hb : S = box S) (a : Cap S p r) (hq : q ∈ S)
    (ht : site t) (rt : edge r t) (tq : t = q ∨ edge t q) (pt : p ≠ t) : False := by
  have hs : ∀ x ∈ S, site x := by rw [hb]; exact fun _ hx => hx.1
  have hv : DiamondConvex.Convex S := by rw [hb]; exact DiamondConvex.box_convex S
  have m := first_between (hs _ a.1) a.2.1 ht (hs q hq) a.2.2.2 rt tq pt
  exact a.2.2.1 (hv a.1 hq ((DiamondConvex.onShortest_iff (hs _ a.1) a.2.1 (hs q hq)).mpr m))

/-- All slab boxes enjoy the stronger global bound. -/
theorem clearance_of_eq_box (hb : S = box S) : Clearance S (185816 ≤ ·) := by
  have hs : ∀ x ∈ S, site x := by rw [hb]; exact fun _ hx => hx.1
  intro p q r t a b ne
  have rq : r ≠ q := fun e => a.2.2.1 (e.symm ▸ b.1)
  have pt : p ≠ t := fun e => b.2.2.1 (e ▸ a.1)
  have nrq : ¬ edge r q := fun e => no_gap hb a b.1 (hs q b.1) e (Or.inl rfl) ne
  have npt : ¬ edge p t :=
    fun e => no_gap hb b a.1 (hs p a.1) (edge_rev e) (Or.inl rfl) ne.symm
  exact separated (hs _ a.1) (hs _ b.1) a.2.1 b.2.1 a.2.2.2 b.2.2.2 ne
    (fun e => npt (e ▸ a.2.2.2)) rq pt nrq npt
    (fun e => no_gap hb a b.1 b.2.1 e (Or.inr (edge_rev b.2.2.2)) pt)

/-- Every threshold in this interval gives the very same connected sets. -/
theorem clearance_iff_eq_box (hs : ∀ x ∈ S, site x) (hc : Connected S)
    {d : ℤ} (lo : 106968 < d) (hi : d ≤ 185816) : Clearance S (d ≤ ·) ↔ S = box S :=
  ⟨fun h => eq_box_of_gt hs hc (fun _ _ _ _ a b ne => lo.trans_le (h a b ne)),
    fun hb _ _ _ _ a b ne => hi.trans (clearance_of_eq_box hb a b ne)⟩

/-- A bound attained by an actual pair of distinct-parent hydrogens. -/
def Minimum (S : Set Point) (d : ℤ) : Prop :=
  Clearance S (d ≤ ·) ∧ ∃ p q r t, Cap S p r ∧ Cap S q t ∧ p ≠ q ∧
    gram (hydrogen p r - hydrogen q t) = d

private theorem unit_bound (hp : site p) (hq : site q) (ne : p ≠ q) :
    3 ≤ gram (p - q) := by
  have l : level (p - q) = level p - level q := by simp [level, Finset.sum_sub_distrib]
  have e : level (p - q) ^ 2 ≤ 1 := by
    rcases hp with hp | hp <;> rcases hq with hq | hq <;> rw [l, hp, hq] <;> decide
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  have u : 0 < ((p - q) i)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hi)
  have v : 0 < ∑ j, ((p - q) j)^2 :=
    lt_of_lt_of_le u (Finset.single_le_sum (f := fun j => ((p - q) j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  change 3 ≤ 4 * (∑ j, ((p - q) j)^2) - level (p - q)^2
  omega

/-- A shared vacancy realizes the smallest possible Gram value. -/
theorem minimum_of_shared (hs : ∀ x ∈ S, site x) (h : ¬ Unshared S) :
    Minimum S 16200 := by
  constructor
  · intro p q r t a b ne
    by_cases e : r = t
    · subst t
      exact (one_gap (hs _ a.1) (hs _ b.1) a.2.1 a.2.2.2 b.2.2.2 ne).ge
    rw [interpolation a.2.2.2 b.2.2.2]
    have := unit_bound (hs _ a.1) (hs _ b.1) ne
    have := unit_bound a.2.1 b.2.1 e
    have := unit_bound a.2.1 (hs _ b.1) (fun x => a.2.2.1 (x.symm ▸ b.1))
    have := unit_bound (hs _ a.1) b.2.1 (fun x => b.2.2.1 (x ▸ a.1))
    omega
  · unfold Unshared at h
    push Not at h
    obtain ⟨p, q, r, a, b, ne⟩ := h
    exact ⟨p, q, r, r, a, b, ne, one_gap (hs _ a.1) (hs _ b.1) a.2.1 a.2.2.2 b.2.2.2 ne⟩

/-- Outside the box class, avoiding shared vacancies fixes the minimum. -/
theorem minimum_of_nonbox (hs : ∀ x ∈ S, site x) (hc : Connected S)
    (hn : S ≠ box S) (u : Unshared S) : Minimum S 106968 := by
  have h := (clearance_iff_unshared hs).mpr u
  refine ⟨h, ?_⟩
  by_contra bad
  apply hn
  apply eq_box_of_gt hs hc
  intro p q r t a b ne
  exact (h a b ne).lt_of_ne (fun e => bad ⟨p, q, r, t, a, b, ne, e.symm⟩)

/-- The two lower cases give attained minima. A box need not have any
distinct-parent pairs at all, so only a universal bound is asserted there. -/
theorem trichotomy (hs : ∀ x ∈ S, site x) (hc : Connected S) :
    Minimum S 16200 ∨ Minimum S 106968 ∨ (S = box S ∧ Clearance S (185816 ≤ ·)) := by
  by_cases h : S = box S
  · exact Or.inr (Or.inr ⟨h, clearance_of_eq_box h⟩)
  by_cases u : Unshared S
  · exact Or.inr (Or.inl (minimum_of_nonbox hs hc h u))
  exact Or.inl (minimum_of_shared hs u)

private def vertex : Fin 4 → Point :=
  ![0, axis 0, axis 0 - axis 1, axis 0 - axis 1 + axis 2]

private theorem half_sites : ∀ x ∈ Set.range vertex, site x := by
  rintro _ ⟨i, rfl⟩
  exact (show ∀ i, site (vertex i) by unfold site; decide) i

private theorem half_connected : Connected (Set.range vertex) := by
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  let P (a b : Fin 4) := ∃ n, DiamondShuffle.Walk (Set.range vertex)
    (vertex a) (dir (vertex a)) (vertex b) n
  have stay (a : Fin 4) : P a a := ⟨0, .nil (Set.mem_range_self _)⟩
  have next {a b c : Fin 4} (e : edge (vertex a) (vertex b)) (h : P b c) : P a c := by
    obtain ⟨n, w⟩ := h
    obtain ⟨⟨k, k'⟩, d⟩ := prescribe (half_sites _ (Set.mem_range_self _))
      (half_sites _ (Set.mem_range_self _)) e
    refine ⟨n+1, .cons k (Set.mem_range_self _) ?_⟩
    rw [← k', ← d]
    exact w
  have e : edge (vertex 0) (vertex 1) := by unfold edge; decide
  have f : edge (vertex 1) (vertex 2) := by unfold edge; decide
  have g : edge (vertex 2) (vertex 3) := by unfold edge; decide
  have center : P 1 j := by
    fin_cases j
    · exact next (edge_rev e) (stay 0)
    · exact stay 1
    · exact next f (stay 2)
    · exact next f (next g (stay 3))
  fin_cases i
  · exact next e center
  · exact center
  · exact next (edge_rev f) center
  · exact next (edge_rev g) (next (edge_rev f) center)

private theorem half_unshared : Unshared (Set.range vertex) := by
  let nbr (i k : Fin 4) := step (vertex i) (dir (vertex i)) k
  have check : ∀ i j k l, i ≠ j → nbr i k = nbr j l → ∃ m, vertex m = nbr i k := by
    unfold nbr
    decide
  rintro _ _ r ⟨⟨i, rfl⟩, hr, nr, pr⟩ ⟨⟨j, rfl⟩, _, _, qr⟩
  obtain ⟨k, a⟩ := (prescribe (half_sites _ (Set.mem_range_self _)) hr pr).1
  obtain ⟨l, b⟩ := (prescribe (half_sites _ (Set.mem_range_self _)) hr qr).1
  by_cases e : i = j
  · rw [e]
  obtain ⟨m, hm⟩ := check i j k l e (a.symm.trans b)
  exact (nr ⟨m, hm.trans a.symm⟩).elim

/-- The four vertices of half a chair attain the weak cutoff. -/
theorem sharp_lower : ∃ S : Set Point, S.Finite ∧ (∀ x ∈ S, site x) ∧
    Connected S ∧ S ≠ box S ∧ Minimum S 106968 := by
  have hn : Set.range vertex ≠ box (Set.range vertex) := by
    intro e
    have bad : axis 2 ∈ Set.range vertex := by
      rw [e]
      refine ⟨by unfold Slab; decide, ?_⟩
      intro i
      refine ⟨⟨vertex 0, Set.mem_range_self _, ?_⟩, ?_⟩
      · fin_cases i <;> decide
      · by_cases h : i = 2
        · subst i
          exact ⟨vertex 3, Set.mem_range_self _, by decide⟩
        · exact ⟨vertex 0, Set.mem_range_self _, by simp [axis, h, vertex]⟩
    obtain ⟨i, hi⟩ := bad
    exact (show ∀ i, vertex i ≠ axis 2 by decide) i hi
  exact ⟨_, Set.finite_range vertex, half_sites, half_connected, hn,
    minimum_of_nonbox half_sites half_connected hn half_unshared⟩

/-- Two adjacent carbons attain the sharp box bound. -/
theorem sharp_upper : ∃ S : Set Point, S.Finite ∧ (∀ x ∈ S, site x) ∧
    Connected S ∧ S = box S ∧ Minimum S 185816 := by
  let S : Set Point := {0, axis 2}
  have hs : ∀ x ∈ S, site x := by
    rintro x (rfl | hx)
    · unfold site; decide
    · change x = axis 2 at hx
      subst x
      unfold site; decide
  have hb : S = box S := by
    refine Set.Subset.antisymm (fun x hx =>
      ⟨hs x hx, fun _ => ⟨⟨x, hx, le_rfl⟩, ⟨x, hx, le_rfl⟩⟩⟩) ?_
    intro x hx
    have h (i : Fin 4) : 0 ≤ x i ∧ x i ≤ axis 2 i := by
      obtain ⟨⟨a, ha, la⟩, ⟨b, hb, ub⟩⟩ := hx.2 i
      change a = 0 ∨ a = axis 2 at ha
      change b = 0 ∨ b = axis 2 at hb
      have e : 0 ≤ axis 2 i := by unfold axis; split <;> decide
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp only [Pi.zero_apply] at * <;> omega
    change x = 0 ∨ x = axis 2
    by_cases e : x 2 = 0
    · left
      funext i
      have := h i
      by_cases a : i = 2
      · simpa [a] using e
      · simp [axis, a] at this
        simp only [Pi.zero_apply]
        omega
    · right
      funext i
      have := h i
      by_cases a : i = 2
      · subst i
        simp [axis] at this ⊢
        omega
      · simp [axis, a] at this ⊢
        omega
  have hc := ((DiamondShuffle.eq_box_iff_connected_chairs hs ⟨0, Or.inl rfl⟩).mp hb).1
  refine ⟨S, Set.toFinite _, hs, hc, hb, clearance_of_eq_box hb,
    0, axis 2, axis 0, axis 2 - axis 1, ?_⟩
  simp only [Cap, S, Set.mem_insert_iff, Set.mem_singleton_iff, site, edge]
  decide

assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.clearance_iff_unshared
assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.chairs_of_gt
assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.eq_box_of_gt
assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.clearance_of_eq_box
assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.clearance_iff_eq_box
assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.minimum_of_shared
assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.minimum_of_nonbox
assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.trichotomy
assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.sharp_lower
assert_kernel_only TetraStereo.Combinatorics.DiamondClearance.sharp_upper

end TetraStereo.Combinatorics.DiamondClearance
