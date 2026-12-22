import TetraStereo.Replication.PairPanel

/-!
# Decoding the two profiles and attaining the local stability constant

Subtract a multiple of the diagonal from each row, then retain just the
coordinatewise minimal rows. Only the measured totals enter this rule.
-/
noncomputable section
namespace Replication.PairPanel

variable {I : Type*} {x y z : I → ℝ} {g B k : ℝ}

def residual (k : ℝ) (H : I → I → ℝ) (i j : I) :=
  H i j - k * (H i i / (k+1))

def decode (k : ℝ) (H : I → I → ℝ) : Set (I → ℝ) :=
  {w | (∃ i, residual k H i = w) ∧ ∀ j, residual k H j ≤ w → w ≤ residual k H j}

theorem residual_winner (hk : 0 ≤ k) (i : I) :
    x ≤ residual k (answer k x y) i ∨ y ≤ residual k (answer k x y) i := by
  have aux (a : ℝ) : (k * a + a) / (k+1) = a := by
    apply (div_eq_iff (by linarith : k+1 ≠ 0)).mpr
    ring
  rcases le_total (k * x i + x i) (k * y i + y i) with a | a
  · right
    intro j
    simp only [residual, answer, max_eq_right a, aux]
    linarith [le_max_right (k*x i+x j) (k*y i+y j)]
  · left
    intro j
    simp only [residual, answer, max_eq_left a, aux]
    linarith [le_max_left (k*x i+x j) (k*y i+y j)]

theorem appears (h : Separated g B x y) (hk : 0 ≤ k) (hB : B ≤ k * g) :
    ∃ i, residual k (answer k x y) i = x := by
  obtain ⟨i, hi⟩ := h.left
  refine ⟨i, ?_⟩
  funext j
  have d : (k * x i + x i) / (k+1) = x i := by
    apply (div_eq_iff (by linarith : k+1 ≠ 0)).mpr
    ring
  rw [residual, row h hk hB hi, row h hk hB hi, d]
  ring

theorem winner_minimal (h : Separated g B x y) (hg : 0 < g) (hk : 0 ≤ k)
    (hB : B ≤ k * g) : x ∈ decode k (answer k x y) := by
  refine ⟨appears h hk hB, fun j hj => ?_⟩
  rcases residual_winner (x := x) (y := y) hk j with hx | hy
  · exact hx
  · obtain ⟨i, hi⟩ := h.right
    linarith [hy i, hj i]

theorem decoder (h : Separated g B x y) (hg : 0 < g) (hk : 0 ≤ k)
    (hB : B ≤ k * g) : decode k (answer k x y) = {x,y} := by
  have sw : answer k y x = answer k x y := by
    funext i j
    exact max_comm _ _
  ext w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨i, rfl⟩, low⟩
    rcases residual_winner (x := x) (y := y) hk i with hx | hy
    · obtain ⟨a, ha⟩ := appears h hk hB
      left
      exact le_antisymm (by simpa only [ha] using low a (ha.le.trans hx)) hx
    · obtain ⟨b, hb⟩ := appears h.swap hk hB
      rw [sw] at hb
      right
      exact le_antisymm (by simpa only [hb] using low b (hb.le.trans hy)) hy
  · rintro (rfl | rfl)
    · exact winner_minimal h hg hk hB
    · rw [← sw]
      exact winner_minimal h.swap hg hk hB

/-- Every dimension at least two attains the bound. The two groups
of coordinates exchange roles according to whether the index equals i. -/
theorem sharp [DecidableEq I] [Nontrivial I] (i : I) (hk : 1 ≤ k)
    (hB : B ≤ k * g) (t : ℝ) (ht : 0 < t) (room : (2*k+1)*t ≤ B-g)
    (small : 2*((2*k+1)*t) < g) :
    ∃ x y u v : I → ℝ, Separated g B x y ∧ Separated g B u v ∧
      (∀ a b, |answer k x y a b - answer k u v a b| ≤ (k+1)*t) ∧
      (∀ r : ℝ, ((Close r x u ∧ Close r y v) ∨ (Close r x v ∧ Close r y u)) ↔
        (k+1)*t + k * (((k+1)*t)/(k+1)) ≤ r) := by
  obtain ⟨j, hj⟩ := exists_ne i
  let R := (2*k+1)*t
  have hr : t ≤ R := by unfold R; nlinarith
  have br : R ≤ B-g := room
  let x := fun a => if i = a then B else 0
  let y := fun a => if i = a then 0 else B
  let u := fun a => if i = a then B-t else R
  have h : Separated g B x y := by
    refine ⟨fun a => ?_, fun a => ?_, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
    · unfold x; split <;> constructor <;> linarith
    · unfold y; split <;> constructor <;> linarith
    · simp only [x, y, if_true]; linarith
    · simp only [x, y, if_neg hj.symm]; linarith
  have h' : Separated g B u y := by
    refine ⟨fun a => ?_, h.boxY, ⟨i, ?_⟩, ⟨j, ?_⟩⟩
    · unfold u; split <;> constructor <;> linarith
    · simp only [u, y, if_true]; linarith
    · simp only [u, y, if_neg hj.symm]; linarith
  have hk0 : 0 ≤ k := by linarith
  have eq : (k+1)*t + k * (((k+1)*t)/(k+1)) = R := by
    rw [mul_div_cancel_left₀ _ (show k+1 ≠ 0 by linarith)]
    unfold R
    ring
  have data (a b : I) : |answer k x y a b - answer k u y a b| ≤ (k+1)*t := by
    by_cases ha : i = a
    · subst a
      rw [row h hk0 hB (show y i + g ≤ x i by simp only [x,y,if_true]; linarith),
          row h' hk0 hB (show y i + g ≤ u i by simp only [u,y,if_true]; linarith)]
      have pos := mul_pos (show 0 < k+1 by linarith) ht
      by_cases hb : i = b
      · simp only [x, u, if_true, if_pos hb]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [x, u, R, if_true, if_neg hb]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have hy : x a + g ≤ y a := by simp only [x,y,if_neg ha]; linarith
      have hv : u a + g ≤ y a := by simp only [u,y,if_neg ha]; linarith
      have w1 := row h.swap hk0 hB hy b
      have w2 := row h'.swap hk0 hB hv b
      unfold answer at *
      rw [max_comm, w1, max_comm, w2, sub_self, abs_zero]
      exact mul_nonneg (by linarith) ht.le
  refine ⟨x,y,u,y,h,h',data,fun r => ?_⟩
  rw [eq]
  constructor
  · rintro (a | a)
    · have z := a.1.2 j
      simp only [u,x,if_neg hj.symm] at z
      linarith
    · have z := a.1.1 i
      simp only [x,y,if_true] at z
      linarith
  · intro hr'
    have a := stable h h' hk0 hB (le_of_eq eq) small data
    have inc {p q : I → ℝ} (c : Close R p q) : Close r p q :=
      ⟨fun l => (c.1 l).trans (by linarith), fun l => (c.2 l).trans (by linarith)⟩
    exact a.imp (fun b => ⟨inc b.1,inc b.2⟩) (fun b => ⟨inc b.1,inc b.2⟩)

#print axioms decoder
#print axioms sharp
end Replication.PairPanel
