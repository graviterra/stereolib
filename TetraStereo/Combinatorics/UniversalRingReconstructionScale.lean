import TetraStereo.Combinatorics.UniversalRingReconstructionDecoder

/-!
# Ordered displacement probes at every positive amplitude

The targeted edge has the unique largest increase in length. Its
increase recovers even an unknown positive amplitude. Comparing the
two squared distances to any third site then distinguishes the two
orientations. These facts use labeled tables. The cell test remains
the separate condition used to align unlabelled observations.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Recover
open HexagonStrip Universal.Choice.Orbit
noncomputable section

variable {I : Type} [DecidableEq I] {p : I → V} {t s : ℝ} {i j k l a : I}

/-- Length increase computed purely from the two squared-distance tables. -/
def increase (D E : Table I) (i j : I) := Real.sqrt (E (i,j)) - Real.sqrt (D (i,j))

private theorem expansion (p : I → V) (t : ℝ) (i j k l : I) :
    increase (table p) (probe p t i j) k l =
      ‖(p k - p l) + (t * (weight i j k - weight i j l)) • (p i - p j)‖ - ‖p k - p l‖ := by
  simp only [increase, probe, table, Real.sqrt_sq (norm_nonneg _), fly, add_sub_add_comm,
    velocity, ← sub_smul, smul_smul, mul_sub]

theorem increase_target (p : I → V) (ht : 0 < t) (ij : i ≠ j) :
    increase (table p) (probe p t i j) i j = 3 * t * ‖p i - p j‖ := by
  have w : weight i j i - weight i j j = 3 := by norm_num [weight,ij.symm]
  have e : p i - p j + (t * 3) • (p i - p j) = (1 + t * 3) • (p i - p j) := by
    rw [add_smul, one_smul]
  rw [expansion, w, e, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  ring

theorem increase_other (p : I → V) (ht : 0 < t)
    (other : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i))) :
    increase (table p) (probe p t i j) k l ≤ 2 * t * ‖p i - p j‖ := by
  have w : |weight i j k - weight i j l| ≤ 2 := by
    unfold weight
    split_ifs <;> norm_num <;> tauto
  rw [expansion, sub_le_iff_le_add']
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht, mul_comm 2 t]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w ht.le) (norm_nonneg _)

theorem increase_strict (inj : Function.Injective p) (ht : 0 < t) (ij : i ≠ j)
    (other : ¬ ((k = i ∧ l = j) ∨ (k = j ∧ l = i))) :
    increase (table p) (probe p t i j) k l < increase (table p) (probe p t i j) i j := by
  rw [increase_target p ht ij]
  exact (increase_other p ht other).trans_lt (mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (by norm_num) ht) (norm_pos_iff.mpr (sub_ne_zero.mpr (inj.ne ij))))

/-- The signed contrast is independent of the position of the stationary site. -/
theorem reversal_gap (p : I → V) (t : ℝ) (ij : i ≠ j) (ai : a ≠ i) (aj : a ≠ j) :
    (probe p t j i (i,a) - probe p t j i (j,a)) -
    (probe p t i j (i,a) - probe p t i j (j,a)) =
      2 * t * (1 + 3*t) * ‖p i - p j‖^2 := by
  have cross : inner ℝ (p i - p a) (p i - p j) - inner ℝ (p j - p a) (p i - p j)
      = ‖p i - p j‖^2 := by
    rw [← inner_sub_left, sub_sub_sub_cancel_right, real_inner_self_eq_norm_sq]
  simp only [probe, fly_square, velocity_entry]
  simp only [velocity, weight, ai, aj, ij, Ne.symm ij, if_false, if_true, zero_smul,
    sub_zero, real_inner_smul_right, ← neg_sub (p i) (p j), inner_neg_right, norm_neg]
  linear_combination 2*t * cross

theorem probe_scale_unique [Fintype I] (hn : 3 ≤ Fintype.card I)
    (inj : Function.Injective p) (ht : 0 < t) (hs : 0 < s) (ij : i ≠ j) (kl : k ≠ l)
    (eq : probe p t i j = probe p s k l) : i = k ∧ j = l ∧ t = s := by
  have edge : (k = i ∧ l = j) ∨ (k = j ∧ l = i) := by
    by_contra ne
    have ne' : ¬ ((i = k ∧ j = l) ∨ (i = l ∧ j = k)) := by
      rintro (⟨u,v⟩ | ⟨u,v⟩)
      · exact ne (Or.inl ⟨u.symm,v.symm⟩)
      · exact ne (Or.inr ⟨v.symm,u.symm⟩)
    have lt := increase_strict inj ht ij ne
    rw [eq] at lt
    exact lt_asymm lt (increase_strict inj hs kl ne')
  have len : ‖p i - p j‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (inj.ne ij))
  have scale : t = s := by
    have h := increase_target p ht ij
    rw [eq] at h
    rcases edge with ⟨u,v⟩ | ⟨u,v⟩
    · rw [u,v,increase_target p hs ij] at h
      exact mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) (mul_right_cancel₀ len h.symm)
    · have flip (D E : Table I) (d : D (i,j) = D (j,i)) (e : E (i,j) = E (j,i)) :
          increase D E i j = increase D E j i := by rw [increase, increase, d, e]
      have symm (q : I → V) : table q (i,j) = table q (j,i) := by
        simp only [table, norm_sub_rev (q i) (q j)]
      rw [u,v,flip (table p) (probe p s j i) (symm p) (symm (fly p (velocity p j i) s)),
        increase_target p hs ij.symm,
        norm_sub_rev (p j) (p i)] at h
      exact mul_left_cancel₀ (by norm_num : (3:ℝ) ≠ 0) (mul_right_cancel₀ len h.symm)
  rcases edge with ⟨u,v⟩ | ⟨u,v⟩
  · exact ⟨u.symm,v.symm,scale⟩
  rw [u,v,← scale] at eq
  have size : ({i,j} : Finset I).card < (Finset.univ : Finset I).card := by
    rw [Finset.card_univ]
    exact lt_of_le_of_lt Finset.card_le_two hn
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card size
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
  have diff := reversal_gap p t ij ha.1 ha.2
  rw [eq, sub_self] at diff
  have pos : 0 < 2 * t * (1 + 3*t) * ‖p i - p j‖^2 := by positivity
  exact (pos.ne diff).elim

theorem probe_unique [Fintype I] (hn : 3 ≤ Fintype.card I)
    (inj : Function.Injective p) (ht : 0 < t) (ij : i ≠ j) (kl : k ≠ l)
    (eq : probe p t i j = probe p t k l) : i = k ∧ j = l := by
  obtain ⟨u,v,_⟩ := probe_scale_unique hn inj ht ht ij kl eq
  exact ⟨u,v⟩

theorem calibrated_iff [Fintype I] (hn : 3 ≤ Fintype.card I)
    (inj : Function.Injective p) (ht : 0 < t) :
    Calibrated p t ↔ ∀ i j, probe p t i j ∈ cell (table p) :=
  ⟨And.left, fun h => ⟨h, fun _ _ _ _ => probe_unique hn inj ht⟩⟩

/-- If the two measured tables individually pass the cell test,
even their unlabelled readings can agree only at equal amplitude.
No cell test is required for the other ordered pairs. -/
theorem pair_scale_orbit [Fintype I] {Y : Type} {m : Marking I} {read : Table I → Y}
    (hn : 3 ≤ Fintype.card I) (inj : Function.Injective p) (h : Faithful m read)
    (ht : 0 < t) (hs : 0 < s) (ij : i ≠ j) (kl : k ≠ l)
    (left : probe p t i j ∈ cell (table p)) (right : probe p s k l ∈ cell (table p)) :
    read (probe p t i j) = read (probe p s k l) ↔
      t = s ∧ ∃ g ∈ stabilizer m (table p), g k = i ∧ g l = j := by
  constructor
  · intro eq
    obtain ⟨g,a,mv⟩ := (h _ _).mp eq
    have fix := (reflects left g).mp (mv.symm ▸ right)
    have same : probe p s (g k) (g l) = probe p t i j := by
      have e := (covariant p fix s k l).trans mv.symm
      have r := congrArg (relabel g⁻¹) e
      rw [relabel_mul,relabel_mul,mul_inv_cancel] at r
      exact r
    obtain ⟨u,v,w⟩ := probe_scale_unique hn inj hs ht (g.injective.ne kl) ij same
    exact ⟨w.symm, g, ⟨a,fix⟩, u, v⟩
  rintro ⟨rfl,g,a,rfl,rfl⟩
  exact (h _ _).mpr ⟨g,a.1,covariant p a.2 t k l⟩

assert_kernel_only pair_scale_orbit
assert_kernel_only increase_target
assert_kernel_only increase_other
assert_kernel_only increase_strict
assert_kernel_only reversal_gap
assert_kernel_only probe_scale_unique
assert_kernel_only probe_unique
assert_kernel_only calibrated_iff

end
end TetraStereo.Combinatorics.RingBoundary.Recover
