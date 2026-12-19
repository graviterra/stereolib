import TetraStereo.Combinatorics.UniversalRingNetworkSensorQuinol

/-!
# Optimal planar hydroquinone readout and impossibility above its limit

Encoding uses only the pair of measured distances at one address, in cis
and trans order. The query still asks whether an allowed correspondence
has the encoded word. Distances alone carry no isotope information.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuinol
open HexagonStrip Universal.Choice.Orbit Equiv Recover Flex Set Quinol
noncomputable section

variable {Y : Type} {f : ℝ × ℝ → Y} {r t : ℝ}

def accepts (f : ℝ × ℝ → Y) (m : Marking Site) (u v : Readout) (g : Perm Site) :=
  ∃ k, Allowed m k ∧ f (u k) = f (v g)

def Works (f : ℝ × ℝ → Y) (r : ℝ) :=
  ∀ u v, Measured r u → Measured r v → ∀ g ∈ K, ∀ m, Marks Bond m →
    (accepts f m u v g ↔ common m (register cis trans g))

/-- It is enough to consider the concrete 2,6 isotope marking at the
end-exchange address to prove impossibility. -/
theorem cannot_flatten (works : Works f r) {u : Readout} (ok : Measured r u) :
    f (u 1) ≠ f (u B) := by
  intro eq
  have b := (candidates_iff B).mpr (.inr (.inr (.inl rfl)))
  have v := works u u ok ok B b _ (ink_marks true)
  exact isotope_test.2 (v.mp ⟨1,(coloured 1).mpr (.inl rfl),eq⟩)

theorem works_cut (l : low + r < t) (h : t ≤ high - r) :
    Works (word t) r := by
  intro u v hu hv g a m hm
  rw [cis_trans_solve a m hm]
  constructor
  · rintro ⟨k,w,e⟩
    exact (compare (in_K hm w) a hu hv l h).mp e ▸ w
  exact fun w => ⟨g,w,(compare a a hu hv l h).mpr rfl⟩

private def offsetRead (d : ℝ) : Readout :=
  fun g => ((ideal g).1 + d,(ideal g).2 + d)

private theorem offset_ok {d : ℝ} (h : |d| ≤ r) : Measured r (offsetRead d) := by
  intro g _
  simpa [offsetRead] using h

/-- The open low side and closed high side correspond to the strict
contact convention. A common offset is enough to witness either failure. -/
theorem cutoff_iff (hr : 0 ≤ r) :
    Works (word t) r ↔ low + r < t ∧ t ≤ high - r := by
  refine ⟨fun w => ?_,fun h => works_cut h.1 h.2⟩
  have b := (candidates_iff B).mpr (.inr (.inr (.inl rfl)))
  have lt : low < high := by linarith only [numerical.2.1,numerical.2.2.1]
  constructor
  · by_contra! h
    have a {x : ℝ} (e : x = low ∨ x = high) : decide (x + r < t) = false := by
      apply decide_eq_false
      rcases e with rfl|rfl <;> linarith
    have p (g : Perm Site) (v : g ∈ K) : word t (offsetRead r g) = (false,false) :=
      Prod.ext (a (levels v).1) (a (levels v).2)
    exact cannot_flatten w (offset_ok (abs_of_nonneg hr).le)
      ((p 1 K.one_mem).trans (p B b).symm)
  by_contra! h
  have a {x : ℝ} (e : x = low ∨ x = high) : decide (x + -r < t) = true := by
    apply decide_eq_true
    rcases e with rfl|rfl <;> linarith
  have p (g : Perm Site) (v : g ∈ K) : word t (offsetRead (-r) g) = (true,true) :=
    Prod.ext (a (levels v).1) (a (levels v).2)
  exact cannot_flatten w (offset_ok (show |-r| ≤ r by rw [abs_neg,abs_of_nonneg hr]))
    ((p 1 K.one_mem).trans (p B b).symm)

/-- One midpoint threshold succeeds below the radius. At equality every
address can report the same raw pair. No deterministic encoding of that
pair, including an unlimited collection of thresholds, then suffices. -/
theorem exact_limit (r : ℝ) :
    (Works (word middle) r ↔ r < radius) ∧
    ((∃ Y : Type, ∃ f : ℝ × ℝ → Y, Works f r) ↔ r < radius) := by
  have yes := fun h : r < radius => works_cut (midpoint h).1 (midpoint h).2
  refine ⟨⟨?_,yes⟩,⟨?_,fun h => ⟨_,_,yes h⟩⟩⟩
  · intro w
    exact lt_of_not_ge fun big => cannot_flatten w (collapse big) rfl
  rintro ⟨_,_,w⟩
  exact lt_of_not_ge fun big => cannot_flatten w (collapse big) rfl

/-- The earlier 2.90 Å threshold is slightly suboptimal. A 0.66 Å
readout bound is certified for the midpoint but fails at 2.90 Å. -/
theorem improvement : Works (word middle) 66 ∧ ¬ Works (word 290) 66 := by
  rw [(exact_limit 66).1,cutoff_iff (by norm_num : (0:ℝ) ≤ 66)]
  exact ⟨by linarith only [limits.1],fun h => by linarith only [numerical.1,h.1]⟩

assert_kernel_only cannot_flatten
assert_kernel_only works_cut
assert_kernel_only cutoff_iff
assert_kernel_only exact_limit
assert_kernel_only improvement
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuinol
