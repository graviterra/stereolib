import TetraStereo.Combinatorics.UniversalMolClarLoopMarginals

/-! # Sharp marginal profile of the fifty-spin phase circle

Within the prescribed one-parameter family, all marginals of
order two coincide. The full three-site data remember exactly
the imaginary part. One four-site marginal suffices for the whole
phase. Real Pauli words require four sites to access its real part.
-/
namespace TetraStereo.Clar.Circle
open Finset Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {u v : ℂ}

theorem xyz_iff : moment u (test false) = moment v (test false) ↔ u.im = v.im := by
  rw [xyz,xyz,div_left_inj' (by norm_num),neg_inj,Complex.ofReal_inj]

theorem xxzz_iff : moment u (test true) = moment v (test true) ↔ u.re = v.re := by
  rw [xxzz,xxzz,div_left_inj' (by norm_num),neg_inj,Complex.ofReal_inj]

theorem pair_of_tests :
    (moment u (test false) = moment v (test false) ∧ moment u (test true) = moment v (test true))
      ↔ u = v := by
  rw [xyz_iff,xxzz_iff,and_comm,Complex.ext_iff]

theorem profile (hu : u * conj u = 1) (hv : v * conj v = 1) (t : ℕ) :
    UpTo t (ensemble u) (ensemble v) ↔
      (3 ≤ t → u.im = v.im) ∧ (4 ≤ t → u.re = v.re) := by
  rw [up_to_iff]
  constructor
  · intro h
    exact ⟨fun k => xyz_iff.mp (h _ (test_weight.1.trans_le k)),
      fun k => xxzz_iff.mp (h _ (test_weight.2.trans_le k))⟩
  · rintro ⟨a,b⟩ w k
    by_cases s : t ≤ 2
    · exact all_two hu hv (k.trans s)
    by_cases p : t ≤ 3
    · exact all_three hu hv (a (by omega)) (k.trans p)
    rw [Complex.ext (b (by omega)) (a (by omega))]

theorem patch_contains (b : Bool) : support (test b) ⊆ patch := by
  intro j h
  have m := (supported b j).mp (mem_filter.mp h).2
  cases b
  · simp [triple] at m
    simp [patch]
    tauto
  exact m

theorem patch_iff : partialTrace (ensemble u) patch = partialTrace (ensemble v) patch ↔ u = v := by
  constructor
  · intro e
    have h := partial_iff.mp e
    exact pair_of_tests.mp ⟨h _ (patch_contains false),h _ (patch_contains true)⟩
  rintro rfl
  rfl

theorem triple_iff (hu : u * conj u = 1) (hv : v * conj v = 1) :
    partialTrace (ensemble u) triple = partialTrace (ensemble v) triple ↔ u.im = v.im := by
  have eq : support (test false) = triple := by
    ext j
    rw [support,mem_filter,and_iff_right (mem_univ _),supported]
    rfl
  constructor
  · exact fun e => xyz_iff.mp (partial_iff.mp e _ eq.subset)
  · exact fun e => partial_iff.mpr fun _ h =>
      all_three hu hv e ((card_le_card h).trans (by decide +kernel))

def XZ (t : ℕ) (u v : ℂ) := ∀ w, Quantum.weight w ≤ t →
  (∀ j, w j ≠ Y) → moment u w = moment v w

theorem re_iff (hu : u * conj u = 1) (hv : v * conj v = 1) :
    u.re = v.re ↔ v = u ∨ v = conj u := by
  rw [← plus_iff hu hv,plus_coordinate u hu,plus_coordinate v hv,
    div_left_inj' (by norm_num [denominator])]
  exact ⟨fun h => by rw [h],fun h => sub_right_injective h⟩

theorem real_profile (hu : u * conj u = 1) (hv : v * conj v = 1) (t : ℕ) :
    XZ t u v ↔ (4 ≤ t → v = u ∨ v = conj u) := by
  constructor
  · exact fun h k => (re_iff hu hv).mp
      (xxzz_iff.mp (h _ (test_weight.2.trans_le k) real_word))
  · intro h w hw r
    by_cases e : t ≤ 3
    · exact real_three hu hv (hw.trans e) r
    rcases h (by omega) with rfl|rfl
    · rfl
    exact real_conj u r

theorem sharp_order (t : ℕ) :
    (∀ a b : ℂ, a * conj a = 1 → b * conj b = 1 →
      UpTo t (ensemble a) (ensemble b) → a = b) ↔ 4 ≤ t := by
  constructor
  · intro h
    by_contra bad
    have e := h 1 (-1) (by simp) (by simp) ((profile (by simp) (by simp) t).mpr
      ⟨fun _ => by simp,fun k => (bad k).elim⟩)
    norm_num at e
  · intro h a b ha hb e
    obtain ⟨i,r⟩ := (profile ha hb t).mp e
    exact Complex.ext (r h) (i (by omega))

assert_kernel_only pair_of_tests
assert_kernel_only profile
assert_kernel_only patch_iff
assert_kernel_only triple_iff
assert_kernel_only real_profile
assert_kernel_only sharp_order
end
end TetraStereo.Clar.Circle
