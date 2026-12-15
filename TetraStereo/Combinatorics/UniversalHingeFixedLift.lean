import TetraStereo.Combinatorics.UniversalHingeFixedScene
import TetraStereo.Combinatorics.UniversalHingeCircleDense

/-! # Bridge insertion without moving any junctions

An existing bar and a third junction determine a plane even if some
other junction triples are collinear. Avoiding these planes leaves
a dense choice of new sites on every strict circle with nonright
angles at its two poles. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {G : Scene} {a b c d x : V}

theorem BarScene.arm (h : BarScene G) (ha : a ∈ G.sites) :
    ∃ S : List (V × V), (∀ q ∈ S, q.1 ≠ 0 ∧ q.2 = a) ∧
      ∀ x, (∀ q ∈ S, ⟪q.1,x-q.2⟫_ℝ ≠ 0) → SkewArm G a x := by
  classical
  let edges := G.bars.filter (fun e => decide (a ≠ e.1 ∧ a ≠ e.2))
  let plane (e : V × V) := (cp (e.1-a) (e.2-a),a)
  refine ⟨edges.map plane,?_,?_⟩
  · intro q hq
    obtain ⟨⟨c,d⟩,mem,rfl⟩ := List.mem_map.mp hq
    obtain ⟨bar,ne⟩ := List.mem_filter.mp mem
    obtain ⟨ac,ad⟩ := of_decide_eq_true ne
    exact ⟨(h.bar (u:=c) (v:=d) bar).2.2.2 a ha ac ad,rfl⟩
  intro x ok c d bar far
  have mem : (c,d) ∈ edges := List.mem_filter.mpr
    ⟨bar,decide_eq_true ⟨far.1,far.2.1⟩⟩
  have ne : ⟪cp (c-a) (d-a),x-a⟫_ℝ ≠ 0 :=
    ok (plane (c,d)) (List.mem_map.mpr ⟨_,mem,rfl⟩)
  rw [normal_dot] at ne
  exact ne

theorem BarScene.lift_open (h : BarScene G) (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (left : s^2 ≠ r^2 + ‖a-b‖^2) (right : r^2 ≠ s^2 + ‖a-b‖^2)
    {W : Set V} (openW : IsOpen W) (seed : ∃ x ∈ W, ‖x-a‖ = r ∧ ‖x-b‖ = s) :
    ∃ x ∈ W, ‖x-a‖ = r ∧ ‖x-b‖ = s ∧ BarScene (G.insert a b x) := by
  obtain ⟨S,hsafe,safe⟩ := Safe.points ab G.sites
  obtain ⟨T,ht,armA⟩ := h.arm ha
  obtain ⟨U,hu,armB⟩ := h.arm hb
  have valid : ∀ q ∈ S ++ (T ++ U), admissiblePlane a b r s q := by
    intro q hq
    rcases List.mem_append.mp hq with e|e
    · exact ⟨(hsafe q e).ne,Or.inr (hsafe q e)⟩
    rcases List.mem_append.mp e with f|f
    · exact admissible_of_pole ab left right (ht q f).1 (Or.inl (ht q f).2)
    exact admissible_of_pole ab left right (hu q f).1 (Or.inr (hu q f).2)
  obtain ⟨y,m,u,v⟩ := seed
  obtain ⟨x,mem,hx,hy,ok⟩ := circle_avoid_open a b r s hr hs ab h1 h2 h3 _ valid u v openW m
  obtain ⟨fresh,bent⟩ := safe x (fun q k => ok q (List.mem_append_left _ k))
  refine ⟨x,mem,hx,hy,h.insert ha hb fresh bent (armA x ?_) (armB x ?_)⟩
  · exact fun q k => ok q (List.mem_append_right _ (List.mem_append_left _ k))
  exact fun q k => ok q (List.mem_append_right _ (List.mem_append_right _ k))

theorem BarScene.equal_lift (h : BarScene G) (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    {r : ℝ} (d : 0 < ‖a-b‖) (bound : ‖a-b‖ < 2*r) :
    ∃ x : V, ‖x-a‖ = r ∧ ‖x-b‖ = r ∧ BarScene (G.insert a b x) := by
  have hr : 0 < r := by linarith
  have ne : r^2 ≠ r^2 + ‖a-b‖^2 := by nlinarith
  have ab := sub_ne_zero.mp (norm_pos_iff.mp d)
  have e : r < r + ‖a-b‖ := by linarith
  have f : ‖a-b‖ < r+r := by linarith
  obtain ⟨x,u,v,_⟩ := circle_avoid a b r r hr hr ab e e f [] (by simp)
  obtain ⟨y,_,g⟩ := h.lift_open ha hb hr hr ab e e f ne ne isOpen_univ
    ⟨x,Set.mem_univ x,u,v⟩
  exact ⟨y,g⟩

assert_kernel_only BarScene.arm
assert_kernel_only BarScene.lift_open
assert_kernel_only BarScene.equal_lift
end
end TetraStereo.Combinatorics.Universal.Hinge
