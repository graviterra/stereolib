import TetraStereo.Combinatorics.UniversalHingePairScene
import TetraStereo.Combinatorics.UniversalHingeCircle

/-! # Inserting a bent bridge at two fixed sites

For each existing edge not incident to the pole, forbid the plane
through that edge and the pole. The circle may be parallel to this
plane, but the plane misses the center whenever its normal is axial
and the triangle has no right angle at that pole. Equal lengths always
satisfy this condition at both poles. -/

namespace TetraStereo.Combinatorics.Universal.Hinge
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {G : Scene} {a b c d x : V}

theorem SkewScene.arm (h : SkewScene G) (ha : a ∈ G.sites) :
    ∃ S : List (V × V), (∀ q ∈ S, q.1 ≠ 0 ∧ q.2 = a) ∧
      ∀ x, (∀ q ∈ S, ⟪q.1,x-q.2⟫_ℝ ≠ 0) → SkewArm G a x := by
  classical
  let edges := G.bars.filter (fun e => decide (a ≠ e.1 ∧ a ≠ e.2))
  let plane (e : V × V) := (cp (e.1-a) (e.2-a),a)
  refine ⟨edges.map plane,?_,?_⟩
  · intro q hq
    obtain ⟨⟨c,d⟩,mem,rfl⟩ := List.mem_map.mp hq
    obtain ⟨bar,ne⟩ := List.mem_filter.mp mem
    obtain ⟨hc,hd,cd⟩ := h.ends (a:=c) (b:=d) bar
    obtain ⟨ac,ad⟩ := of_decide_eq_true ne
    exact ⟨h.bent ha hc hd ac ad cd,rfl⟩
  intro x ok c d bar far
  have mem : (c,d) ∈ edges := List.mem_filter.mpr
    ⟨bar,decide_eq_true ⟨far.1,far.2.1⟩⟩
  have ne : ⟪cp (c-a) (d-a),x-a⟫_ℝ ≠ 0 :=
    ok (plane (c,d)) (List.mem_map.mpr ⟨_,mem,rfl⟩)
  rw [normal_dot] at ne
  exact ne

theorem SkewScene.lift (h : SkewScene G) (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (ab : a ≠ b)
    (h1 : r < s + ‖a-b‖) (h2 : s < r + ‖a-b‖) (h3 : ‖a-b‖ < r+s)
    (left : s^2 ≠ r^2 + ‖a-b‖^2) (right : r^2 ≠ s^2 + ‖a-b‖^2) :
    ∃ x : V, ‖x-a‖ = r ∧ ‖x-b‖ = s ∧ SkewScene (G.insert a b x) := by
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
  obtain ⟨x,hx,hy,ok⟩ := circle_avoid a b r s hr hs ab h1 h2 h3 _ valid
  obtain ⟨fresh,bent⟩ := safe x (fun q m => ok q (List.mem_append_left _ m))
  refine ⟨x,hx,hy,h.insert ha hb fresh bent (armA x ?_) (armB x ?_)⟩
  · exact fun q m => ok q (List.mem_append_right _ (List.mem_append_left _ m))
  exact fun q m => ok q (List.mem_append_right _ (List.mem_append_right _ m))

theorem SkewScene.equal_lift (h : SkewScene G) (ha : a ∈ G.sites) (hb : b ∈ G.sites)
    {r : ℝ} (d : 0 < ‖a-b‖) (bound : ‖a-b‖ < 2*r) :
    ∃ x : V, ‖x-a‖ = r ∧ ‖x-b‖ = r ∧ SkewScene (G.insert a b x) := by
  have hr : 0 < r := by linarith
  have ne : r^2 ≠ r^2 + ‖a-b‖^2 := by nlinarith
  exact h.lift ha hb hr hr (sub_ne_zero.mp (norm_pos_iff.mp d))
    (by linarith) (by linarith) (by linarith) ne ne

assert_kernel_only SkewScene.arm
assert_kernel_only SkewScene.lift
assert_kernel_only SkewScene.equal_lift
end
end TetraStereo.Combinatorics.Universal.Hinge
