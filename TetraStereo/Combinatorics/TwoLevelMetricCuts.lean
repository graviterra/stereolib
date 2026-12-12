import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import TetraStereo.KernelOnly

/-! # Unknown scale for sparse two-level squared distances

At a labelled measured edge, the squared spatial distance is a positive
scale times a positive template squared length, plus a fixed positive gap
if the two endpoint levels differ. We characterize collisions between
distinct crossing indicators. The algebra does not require finiteness;
in particular it applies to every nonempty finite set of measured edges.
Which indicators are cuts of a given graph is an external restriction.
-/

namespace TetraStereo.Combinatorics.TwoLevelMetricCuts

variable {E : Type*}

structure Model (E : Type*) where
  cross : E → Bool
  scale : ℚ
  gap : ℚ
  scale_pos : 0 < scale
  gap_pos : 0 < gap

def allEdges : E → Bool := fun _ => true

def measured (d : E → ℚ) (p : Model E) (e : E) : ℚ :=
  p.scale * d e + if p.cross e then p.gap else 0

theorem cut_eq_of_equal_scale {d : E → ℚ} {p r : Model E}
    (obs : measured d p = measured d r) (hs : p.scale = r.scale) : p.cross = r.cross := by
  funext e
  have h := congrFun obs e
  cases hp : p.cross e <;> cases hr : r.cross e <;> try rfl
  all_goals
    simp [measured, hp, hr, hs] at h
    linarith [p.gap_pos, r.gap_pos]

/-- In increasing scale order, the smaller-scale solution crosses every edge;
the other solution determines each template length by an explicit formula. -/
theorem ordered_collision {d : E → ℚ} {p r : Model E} (hd : ∀ e, 0 < d e)
    (obs : measured d p = measured d r) (hs : p.scale < r.scale) :
    p.cross = allEdges ∧
      ∀ e, d e = (p.gap - (if r.cross e then r.gap else 0)) / (r.scale - p.scale) := by
  have full (e : E) : p.cross e = true := by
    have h := congrFun obs e
    have strict := mul_lt_mul_of_pos_right hs (hd e)
    cases hp : p.cross e
    · exfalso
      cases hr : r.cross e
      · simp [measured, hp, hr, hs.ne, (hd e).ne'] at h
      · simp [measured, hp, hr] at h
        linarith [r.gap_pos]
    · rfl
  refine ⟨funext full, fun e => ?_⟩
  have h := congrFun obs e
  simp only [measured, full e, if_true] at h
  apply (eq_div_iff (sub_ne_zero.mpr hs.ne')).mpr
  linarith only [h]

private theorem exists_value_of_ne_constant {f : E → Bool} {b : Bool}
    (h : f ≠ fun _ => b) : ∃ e, f e = !b := by
  classical
  by_contra! absent
  apply h
  funext e
  have he := absent e
  cases b <;> cases hbit : f e <;> simp_all

/-- For distinct cuts, an empty higher-scale cut gives a constant template.
Otherwise the template takes exactly two distinct positive values and the
higher-scale cut consists precisely of the edges with the smaller value. -/
theorem ordered_cut_levels {d : E → ℚ} {p r : Model E} (hd : ∀ e, 0 < d e)
    (obs : measured d p = measured d r) (hs : p.scale < r.scale) (ne : p.cross ≠ r.cross) :
    (r.cross = (fun _ => false) ∧ ∀ e f, d e = d f) ∨
    ∃ lo hi : ℚ, 0 < lo ∧ lo < hi ∧ (∃ e, r.cross e = true) ∧
      (∃ e, r.cross e = false) ∧ ∀ e, d e = if r.cross e then lo else hi := by
  obtain ⟨full, formula⟩ := ordered_collision hd obs hs
  by_cases empty : r.cross = (fun _ => false)
  · exact Or.inl ⟨empty, fun e f => by rw [formula e, formula f, empty]⟩
  right
  have notFull : r.cross ≠ allEdges := fun hr => ne (full.trans hr.symm)
  obtain ⟨u, hu⟩ : ∃ e, r.cross e = true := exists_value_of_ne_constant empty
  obtain ⟨v, hv⟩ : ∃ e, r.cross e = false := exists_value_of_ne_constant notFull
  let den := r.scale - p.scale
  have dpos : 0 < den := sub_pos.mpr hs
  let lo := (p.gap - r.gap)/den
  let hi := p.gap/den
  have levels (e : E) : d e = if r.cross e then lo else hi := by
    rw [formula e]
    cases r.cross e <;> simp [lo, hi, den]
  have eqlo : d u = lo := by simpa [hu] using levels u
  have strict : lo < hi := by
    apply (div_lt_div_iff_of_pos_right dpos).mpr
    linarith [r.gap_pos]
  exact ⟨lo, hi, eqlo ▸ hd u, strict, ⟨u, hu⟩, ⟨v, hv⟩, levels⟩

/-- Converse at scales one and two. A second indicator different from all
edges yields distinct indicators with the same readings on this template. -/
theorem collision_witness {d : E → ℚ} {other : E → Bool} {a b : ℚ}
    (ha : 0 < a) (hb : 0 < b) (hd : ∀ e, 0 < d e)
    (shape : ∀ e, d e = a - (if other e then b else 0)) (diff : other ≠ allEdges) :
    ∃ p r : Model E, p.scale = 1 ∧ r.scale = 2 ∧ p.cross = allEdges ∧ r.cross = other ∧
      p.cross ≠ r.cross ∧ measured d p = measured d r ∧ ∀ e, 0 < measured d p e := by
  let p : Model E := ⟨allEdges, 1, a, by decide, ha⟩
  let r : Model E := ⟨other, 2, b, by decide, hb⟩
  refine ⟨p, r, rfl, rfl, rfl, rfl, Ne.symm diff, ?_, ?_⟩
  · funext e
    simp [measured, p, r, allEdges, shape e]
    linarith
  · intro e
    simpa [measured, p, allEdges] using add_pos (hd e) ha

/-- Any admissible family excluding the full indicator identifies the cut. -/
theorem identifiable_of_omits_all {d : E → ℚ} {p r : Model E} (hd : ∀ e, 0 < d e)
    (admissible : (E → Bool) → Prop) (omits : ¬ admissible allEdges)
    (hp : admissible p.cross) (hr : admissible r.cross) (obs : measured d p = measured d r) :
    p.cross = r.cross := by
  rcases lt_trichotomy p.scale r.scale with h | h | h
  · exact (omits ((ordered_collision hd obs h).1 ▸ hp)).elim
  · exact cut_eq_of_equal_scale obs h
  · exact (omits ((ordered_collision hd obs.symm h).1 ▸ hr)).elim

def HasThreeValues (f : E → ℚ) : Prop :=
  ∃ i j k, f i ≠ f j ∧ f i ≠ f k ∧ f j ≠ f k

private theorem not_three_of_bit {f : E → ℚ} (bit : E → Bool)
    (g : Bool → ℚ) (factor : ∀ e, f e = g (bit e)) : ¬ HasThreeValues f := by
  rintro ⟨i, j, k, hij, hik, hjk⟩
  rw [factor i, factor j] at hij
  rw [factor i, factor k] at hik
  rw [factor j, factor k] at hjk
  cases hi : bit i <;> cases hj : bit j <;> cases hk : bit k <;> simp_all

private theorem ordered_range {d : E → ℚ} {p r : Model E} (hd : ∀ e, 0 < d e)
    (obs : measured d p = measured d r) (hs : p.scale < r.scale) :
    ¬ (HasThreeValues d ∨ HasThreeValues (measured d p)) := by
  obtain ⟨full, formula⟩ := ordered_collision hd obs hs
  let g (b : Bool) := (p.gap - (if b then r.gap else 0))/(r.scale - p.scale)
  rintro (three | three)
  · exact not_three_of_bit r.cross g formula three
  · apply not_three_of_bit r.cross (fun b => p.scale*g b + p.gap) _ three
    intro e
    simp [measured, full, allEdges, g, formula e]

/-- Three distinct template lengths, or three distinct measured lengths,
force the same crossing indicator under all positive calibrations. -/
theorem identifiable_of_three {d : E → ℚ} {p r : Model E} (hd : ∀ e, 0 < d e)
    (obs : measured d p = measured d r)
    (three : HasThreeValues d ∨ HasThreeValues (measured d p)) : p.cross = r.cross := by
  rcases lt_trichotomy p.scale r.scale with h | h | h
  · exact (ordered_range hd obs h three).elim
  · exact cut_eq_of_equal_scale obs h
  · rw [obs] at three
    exact (ordered_range hd obs.symm h three).elim

assert_kernel_only TetraStereo.Combinatorics.TwoLevelMetricCuts.cut_eq_of_equal_scale
assert_kernel_only TetraStereo.Combinatorics.TwoLevelMetricCuts.ordered_collision
assert_kernel_only TetraStereo.Combinatorics.TwoLevelMetricCuts.ordered_cut_levels
assert_kernel_only TetraStereo.Combinatorics.TwoLevelMetricCuts.collision_witness
assert_kernel_only TetraStereo.Combinatorics.TwoLevelMetricCuts.identifiable_of_omits_all
assert_kernel_only TetraStereo.Combinatorics.TwoLevelMetricCuts.identifiable_of_three

end TetraStereo.Combinatorics.TwoLevelMetricCuts
