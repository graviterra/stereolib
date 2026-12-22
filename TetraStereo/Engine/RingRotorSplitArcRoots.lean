import TetraStereo.Engine.RingRotorSplitArcMesh

/-! # A count of all distinct zeros, allowing an infinite count -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace TetraStereo.Engine.RingSaddle.Spectral.Mesh
variable {f : ℝ → ℝ} {s t : ℝ}

def roots (f : ℝ → ℝ) (s t : ℝ) : ℝ≥0∞ :=
  ⨆ A : Finset ℝ, ⨆ (_ : ∀ x ∈ A, x ∈ Ioo s t ∧ f x = 0), (A.card : ℝ≥0∞)

lemma sampling_lower (hf : Continuous f) (h : s < t) (n : ℕ) :
    ((edges f s t n).card : ℝ≥0∞) ≤ roots f s t := by
  classical
  have hi (i : ℕ) (he : i ∈ edges f s t n) :
      ∃ x ∈ Ioo (node s t n i) (node s t n (i+1)), f x = 0 := by
    have hh := (Finset.mem_filter.mp he).2
    have hl := (mono h n).monotone (Nat.le_succ i)
    rcases mul_neg_iff.mp hh with ⟨hx,hy⟩|⟨hx,hy⟩
    · exact intermediate_value_Ioo' hl hf.continuousOn ⟨hy,hx⟩
    · exact intermediate_value_Ioo hl hf.continuousOn ⟨hx,hy⟩
  choose! p hp hz using hi
  have ho (i j : ℕ) (hij : i < j) (hi : i ∈ edges f s t n) (hj : j ∈ edges f s t n) :
      p i < p j := (hp i hi).2.trans_le ((mono h n).monotone hij) |>.trans (hp j hj).1
  have hj : Set.InjOn p (edges f s t n) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with ht|ht|ht
    · exact False.elim ((ho i j ht hi hj).ne he)
    · exact ht
    · exact False.elim ((ho j i ht hj hi).ne he.symm)
  have hb : ∀ x ∈ (edges f s t n).image p, x ∈ Ioo s t ∧ f x = 0 := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    have hl : i < n+1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hu : node s t n (i+1) ≤ t := by simpa using (mono h n).monotone hl
    have hs : s ≤ node s t n i := by simpa using (mono h n).monotone (Nat.zero_le i)
    exact ⟨⟨hs.trans_lt (hp i hi).1,(hp i hi).2.trans_le hu⟩,hz _ hi⟩
  exact le_iSup_of_le ((edges f s t n).image p) (le_iSup_of_le hb
    (by rw [Finset.card_image_of_injOn hj]))

lemma samples_fill (hf : Continuous f) (hc : Both f) (h : s < t)
    (hn : ∀ n i, f (node s t n i) ≠ 0) (A : Finset ℝ)
    (ha : ∀ x ∈ A, x ∈ Ioo s t ∧ f x = 0) :
    ∀ᶠ n in atTop, A.card ≤ (edges f s t n).card := by
  obtain ⟨U,hU,hd⟩ := A.finite_toSet.t2_separation
  have he : ∀ᶠ n in atTop, ∀ x ∈ A, ∃ l ∈ edges f s t n, node s t n l ∈ U x :=
    (eventually_all_finite A.finite_toSet).mpr fun x hx =>
      detect hf hc h hn (ha x hx).1 (ha x hx).2 ((hU x).2.mem_nhds (hU x).1)
  filter_upwards [he] with n he
  choose! l hl hw using he
  refine Finset.card_le_card_of_injOn l (fun x hx => hl x hx) ?_
  intro x hx y hy hxy
  by_contra hne
  have ha := hw x hx
  rw [hxy] at ha
  exact Set.disjoint_left.mp (hd hx hy hne) ha (hw y hy)

theorem count_limit (hf : Continuous f) (hc : Both f) (h : s < t)
    (hn : ∀ n i, f (node s t n i) ≠ 0) :
    roots f s t = liminf (fun n => ((edges f s t n).card : ℝ≥0∞)) atTop := by
  apply le_antisymm
  · refine iSup_le fun A => iSup_le fun ha => le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [samples_fill hf hc h hn A ha] with n he
    exact_mod_cast he
  · exact (liminf_le_limsup).trans
      (limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall (sampling_lower hf h)))

assert_kernel_only sampling_lower
assert_kernel_only count_limit
end TetraStereo.Engine.RingSaddle.Spectral.Mesh
