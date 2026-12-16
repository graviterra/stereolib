import TetraStereo.Combinatorics.UniversalMolFluxDepthRingExchange

/-!
# A cyclic exchange changes one vertex depth modulo translation

The cyclic difference of a change at a single vertex has two nonzero
entries, one on each incident edge, with opposite values. For unit rises
and falls this forces a swap of opposite signs and a change of exactly
two depth units. Conversely the two changes in edge signs integrate to
a single vertex change plus a constant. The convention at index zero
uses the last edge as its incoming edge.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip
variable {n : ℕ} {x y : Record n}

private def after (n i : ℕ) : ℕ := if i+1 = 4*n+2 then 0 else i+1
private def before (n j : ℕ) : ℕ := if j = 0 then 4*n+1 else j-1

private theorem after_lt {i : ℕ} (hi : i < 4*n+2) : after n i < 4*n+2 := by
  unfold after
  split <;> omega

private theorem after_ne {i : ℕ} (_hi : i < 4*n+2) : after n i ≠ i := by
  unfold after
  split <;> omega

private theorem before_lt {j : ℕ} (hj : j < 4*n+2) : before n j < 4*n+2 := by
  unfold before
  split <;> omega

private theorem before_ne {j : ℕ} (_hj : j < 4*n+2) : before n j ≠ j := by
  unfold before
  split <;> omega

private theorem arrival {i j : ℕ} (_hi : i < 4*n+2) (hj : j < 4*n+2) :
    after n i = j ↔ i = before n j := by
  unfold after before
  split_ifs <;> omega

private noncomputable def unitRise (x : Record n) (i : ℕ) : ℝ :=
  if edge x i then 1 else -1

private noncomputable def spike (j : ℕ) (d : ℝ) (i : ℕ) : ℝ :=
  if i = j then d else 0

private theorem rise_eq (x y : Record n) (a b : ℕ) :
    unitRise x a = unitRise y b ↔ edge x a = edge y b := by
  unfold unitRise
  cases edge x a <;> cases edge y b <;> norm_num

private theorem rise_change {a : ℕ} {d : ℝ} (ne : d ≠ 0)
    (h : unitRise y a - unitRise x a = d) : d = 2 ∨ d = -2 := by
  subst d
  unfold unitRise at ne ⊢
  revert ne
  cases edge x a <;> cases edge y a <;> norm_num

private theorem ordered {a j : ℕ} (ha : a < 4*n+2) (hj : j < 4*n+2)
    (hit : after n a = j) (ne : edge x a ≠ edge x j)
    (aj : edge y a = edge x j) (ja : edge y j = edge x a)
    (fixed : ∀ i, i < 4*n+2 → i ≠ a → i ≠ j → edge y i = edge x i) :
    ∃ k < 4*n+2, ∃ d : ℝ, d ≠ 0 ∧ ∀ i < 4*n+2,
      unitRise y i - unitRise x i = spike k d (after n i) - spike k d i := by
  refine ⟨j,hj,unitRise x j - unitRise x a,sub_ne_zero.mpr
    (fun e => ne ((rise_eq ..).mp e).symm),?_⟩
  have away : a ≠ j := fun eq => ne (congrArg (edge x) eq)
  intro i hi
  by_cases ia : i = a
  · subst i
    rw [(rise_eq ..).mpr aj]
    simp [spike,hit,away]
  by_cases ij : i = j
  · subst i
    rw [(rise_eq ..).mpr ja]
    simp [spike,after_ne hj]
  have miss : after n i ≠ j := by
    rw [ne_eq,arrival hi hj,← (arrival ha hj).mp hit]
    exact ia
  rw [(rise_eq ..).mpr (fixed i hi ia ij)]
  simp [spike,miss,ij]

private theorem gradient (h : Turn x y) :
    ∃ j < 4*n+2, ∃ d : ℝ, d ≠ 0 ∧ ∀ i < 4*n+2,
      unitRise y i - unitRise x i = spike j d (after n i) - spike j d i := by
  obtain ⟨a,b,ha,hb,adj,ne,ab,ba,fixed⟩ := h
  have orient : after n a = b ∨ after n b = a := by
    unfold Nat.dist at adj
    unfold after
    split_ifs <;> omega
  rcases orient with hit|hit
  · exact ordered ha hb hit ne ab ba fixed
  exact ordered hb ha hit ne.symm ba ab (fun i hi ib ia => fixed i hi ia ib)

private theorem swapped {a b : ℕ} {d : ℝ} (ne : d ≠ 0)
    (up : unitRise y a - unitRise x a = d)
    (down : unitRise y b - unitRise x b = -d) :
    edge x a ≠ edge x b ∧ edge y a = edge x b ∧ edge y b = edge x a := by
  subst d
  unfold unitRise at ne down
  revert ne down
  cases edge x a <;> cases edge x b <;> cases edge y a <;> cases edge y b <;>
    norm_num

private theorem gradient_turn {j : ℕ} {d : ℝ} (hj : j < 4*n+2) (ne : d ≠ 0)
    (grad : ∀ i < 4*n+2,
      unitRise y i - unitRise x i = spike j d (after n i) - spike j d i) :
    Turn x y ∧ (d = 2 ∨ d = -2) := by
  let a := before n j
  have ha : a < 4*n+2 := before_lt hj
  have hit : after n a = j := (arrival ha hj).mpr rfl
  have away : a ≠ j := before_ne hj
  have up : unitRise y a - unitRise x a = d := by
    rw [grad a ha]
    simp [spike,hit,away]
  have down : unitRise y j - unitRise x j = -d := by
    rw [grad j hj]
    simp [spike,after_ne hj]
  obtain ⟨diff,aj,ja⟩ := swapped ne up down
  refine ⟨⟨a,j,ha,hj,?_,diff,aj,ja,?_⟩,rise_change ne up⟩
  · unfold a before Nat.dist
    split <;> omega
  intro i hi ia ij
  have miss : after n i ≠ j := mt (arrival hi hj).mp ia
  apply (rise_eq ..).mp
  apply sub_eq_zero.mp
  rw [grad i hi]
  simp [spike,miss,ij]

variable {p q : ℕ → ℝ}

private theorem cyclic_rise (close : p (4*n+2) = p 0)
    (steps : ∀ i < 4*n+2, p (i+1) - p i = if edge x i then 1 else -1)
    (i : ℕ) (hi : i < 4*n+2) : p (after n i) - p i = unitRise x i := by
  have eq : p (after n i) = p (i+1) := by
    unfold after
    split
    next h => rw [h,close]
    rfl
  rw [eq]
  exact steps i hi

private theorem integrate_spike {j : ℕ} {d : ℝ}
    (grad : ∀ i < 4*n+2,
      unitRise y i - unitRise x i = spike j d (after n i) - spike j d i)
    (hp : ∀ i < 4*n+2, p (i+1) - p i = if edge x i then 1 else -1)
    (hq : ∀ i < 4*n+2, q (i+1) - q i = if edge y i then 1 else -1) :
    ∃ c : ℝ, ∀ i < 4*n+2, q i - p i = c + spike j d i := by
  refine ⟨q 0 - p 0 - spike j d 0,?_⟩
  intro i hi
  induction i with
  | zero => ring
  | succ i ih =>
    have lt : i < 4*n+2 := by omega
    have step := grad i lt
    have eq : after n i = i+1 := if_neg (by omega)
    rw [eq] at step
    have px : p (i+1) - p i = unitRise x i := hp i lt
    have qy : q (i+1) - q i = unitRise y i := hq i lt
    linarith [ih lt]

/-- The displacement at the exceptional vertex is exactly two depth units.
This includes a change at the vertex where the traversal starts. -/
theorem corner_turn
    (cp : p (4*n+2) = p 0) (cq : q (4*n+2) = q 0)
    (hp : ∀ i < 4*n+2, p (i+1) - p i = if edge x i then 1 else -1)
    (hq : ∀ i < 4*n+2, q (i+1) - q i = if edge y i then 1 else -1)
    {j : ℕ} (hj : j < 4*n+2) {c d : ℝ} (ne : d ≠ 0)
    (change : ∀ i < 4*n+2, q i - p i = c + if i = j then d else 0) :
    Turn x y ∧ (d = 2 ∨ d = -2) := by
  apply gradient_turn hj ne
  intro i hi
  rw [← cyclic_rise cq hq i hi,← cyclic_rise cp hp i hi]
  unfold spike
  linarith [change i hi,change _ (after_lt hi)]

theorem turn_iff_corner (x y : Record n) (p q : ℕ → ℝ)
    (cp : p (4*n+2) = p 0) (cq : q (4*n+2) = q 0)
    (hp : ∀ i < 4*n+2, p (i+1) - p i = if edge x i then 1 else -1)
    (hq : ∀ i < 4*n+2, q (i+1) - q i = if edge y i then 1 else -1) :
    Turn x y ↔ ∃ j < 4*n+2, ∃ c d : ℝ, d ≠ 0 ∧
      ∀ i < 4*n+2, q i - p i = c + if i = j then d else 0 := by
  constructor
  · intro h
    obtain ⟨j,hj,d,ne,grad⟩ := gradient h
    obtain ⟨c,eq⟩ := integrate_spike grad hp hq
    exact ⟨j,hj,c,d,ne,eq⟩
  rintro ⟨j,hj,c,d,ne,eq⟩
  exact (corner_turn cp cq hp hq hj ne eq).1

assert_kernel_only corner_turn
assert_kernel_only turn_iff_corner

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Port.Flux.Depth.Ring.Flip
