import TetraStereo.Gaussian.ScalarTower
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Graviterra — constructing independent iterates from finite blocks

We prove the pointwise rank estimate, then turn sections of the last layers of
disjoint blocks in a filtration into an independent tower. The hypotheses for
the final theorem are selected finite sections and support estimates. Obtaining
those sections by measurable profile comparison in the Gaussian algebra is a
written step. We derive continuity from the rank axioms here.
-/

noncomputable section
namespace Graviterra.ScalarBlocks

open Finset Function Graviterra.ScalarTower

variable {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]

/-- For a decreasing profile sequence, the last entry of each block of n
layers bounds every entry of the following block. -/
theorem block_mass (e : ℕ → ℝ) (he : Antitone e) (n k : ℕ) :
    ∑ i ∈ range ((k + 1) * n), e i ≤
    (n : ℝ) * e 0 + n * ∑ j ∈ range k, e ((j + 1) * n - 1) := by
  have bound (b : ℕ) : ∑ i ∈ range n, e (b + i) ≤ (n : ℝ) * e (b - 1) := by
    calc
      _ ≤ ∑ _i ∈ range n, e (b - 1) := by
        apply sum_le_sum
        intro i _
        exact he (by omega)
      _ = _ := by simp
  induction k with
  | zero => simpa using bound 0
  | succ k ih =>
    rw [show (k + 1 + 1) * n = (k + 1) * n + n from Nat.succ_mul _ _,
      sum_range_add, sum_range_succ (fun j => e ((j + 1) * n - 1)) k, mul_add,
      ← add_assoc]
    exact add_le_add ih (bound _)

/-- A finite number of last layers suffice at each chamber point. -/
theorem plenty (e : ℕ → ℝ) (he : Antitone e) (h₀ : ∀ i, 0 ≤ e i)
    (h : ∃ m, 1 < ∑ i ∈ range m, e i) (n : ℕ) (hn : 0 < n)
    (hs : (n : ℝ) * e 0 ≤ 1 / 4) :
    ∃ k, 3 / 4 < (n : ℝ) * ∑ j ∈ range k, e ((j + 1) * n - 1) := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hle : m ≤ (m + 1) * n := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hn)
  have he' := sum_le_sum_of_subset_of_nonneg (f := e) (range_mono hle)
    (fun i _ _ => h₀ i)
  linarith only [hs, hm, he', block_mass e he n m]

/-- Terms in distinct layers are independent if none can drop to an earlier
layer unless the corresponding coefficient kills the original section. -/
theorem layers {ι : Type*} (H : ℕ → Submodule A V) (hH : Monotone H)
    (s : Finset ι) (l : ι → ℕ) (hl : Set.InjOn l (↑s : Set ι))
    (z : ι → V) (hz : ∀ i ∈ s, z i ∈ H (l i + 1))
    (lower : ∀ i ∈ s, z i ∈ H (l i) → z i = 0)
    (h : ∑ i ∈ s, z i = 0) : ∀ i ∈ s, z i = 0 := by
  classical
  intro i hi
  by_contra hne
  let t := s.filter fun j => z j ≠ 0
  obtain ⟨j, hj, hmax⟩ := exists_max_image t l ⟨i, mem_filter.mpr ⟨hi, hne⟩⟩
  obtain ⟨hjs, hjn⟩ := mem_filter.mp hj
  apply hjn
  apply lower j hjs
  have hm : ∑ a ∈ s.erase j, z a ∈ H (l j) := by
    apply Submodule.sum_mem
    intro a ha
    obtain ⟨hne', has⟩ := mem_erase.mp ha
    by_cases haz : z a = 0
    · rw [haz]
      exact Submodule.zero_mem _
    have hle := hmax a (mem_filter.mpr ⟨has, haz⟩)
    have hlt : l a < l j := lt_of_le_of_ne hle (fun eq => hne' (hl has hjs eq))
    exact hH hlt (hz a has)
  rw [← add_sum_erase s z hjs, ← eq_neg_iff_add_eq_zero] at h
  rw [h]
  exact Submodule.neg_mem _ hm

variable (U : Module.End A V) (H : ℕ → Submodule A V)

lemma forward (step : ∀ j, ∀ v ∈ H j, U v ∈ H (j + 1))
    (i j : ℕ) {v : V} (hv : v ∈ H j) : (U ^ i) v ∈ H (j + i) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact step _ _ ih

lemma block_index (n : ℕ) {a b u v : ℕ} (hu : u < n) (hv : v < n)
    (he : a * n + u = b * n + v) : a = b ∧ u = v := by
  have ha : a = b := by
    rcases lt_trichotomy a b with hab | hab | hab
    · have h := Nat.mul_le_mul_right n hab
      rw [Nat.succ_mul] at h
      omega
    · exact hab
    · have h := Nat.mul_le_mul_right n hab
      rw [Nat.succ_mul] at h
      omega
  rw [ha] at he
  exact ⟨ha, Nat.add_left_cancel he⟩

/-- A finite family of sections and the idempotent they represent jointly. -/
structure Sections (n k : ℕ) (p : A) (w : ℕ → V) : Prop where
  mono : Monotone H
  step : ∀ j, ∀ v ∈ H j, U v ∈ H (j + 1)
  start : ∀ j < k, w j ∈ H (j * n + 1)
  last : ∀ j < k, ∀ a : A, (U ^ (n - 1)) (a • w j) ∈ H (j * n + (n - 1)) →
    a • w j = 0
  fixed : ∀ j < k, p • w j = w j
  joint : ∀ a : A, (∀ j < k, a • w j = 0) → a * p = 0

theorem independent {n k : ℕ} {p : A} {w : ℕ → V} (B : Sections U H n k p w)
    (c : ℕ → A) (eq : ∑ i ∈ range n, c i • ((U ^ i) (∑ j ∈ range k, w j)) = 0) :
    ∀ i < n, c i * p = 0 := by
  let s := range k ×ˢ range n
  let l : ℕ × ℕ → ℕ := fun t => t.1 * n + t.2
  let z : ℕ × ℕ → V := fun t => (U ^ t.2) (c t.2 • w t.1)
  have inj : Set.InjOn l (↑s : Set (ℕ × ℕ)) := by
    rintro ⟨a, u⟩ ha ⟨b, v⟩ hb h
    have hu : u < n := mem_range.mp (mem_product.mp ha).2
    have hv : v < n := mem_range.mp (mem_product.mp hb).2
    exact Prod.ext (block_index n hu hv h).1 (block_index n hu hv h).2
  have upper : ∀ t ∈ s, z t ∈ H (l t + 1) := by
    rintro ⟨j, i⟩ ht
    have hj : j < k := mem_range.mp (mem_product.mp ht).1
    change (U ^ i) (c i • w j) ∈ H (j * n + i + 1)
    rw [show j * n + i + 1 = j * n + 1 + i by omega]
    exact forward U H B.step i _ (Submodule.smul_mem _ _ (B.start j hj))
  have drop : ∀ t ∈ s, z t ∈ H (l t) → c t.2 • w t.1 = 0 := by
    rintro ⟨j, i⟩ ht h
    have hj : j < k := mem_range.mp (mem_product.mp ht).1
    have hi : i < n := mem_range.mp (mem_product.mp ht).2
    apply B.last j hj
    have ht' := forward U H B.step (n - 1 - i) (j * n + i)
      (v := (U ^ i) (c i • w j)) h
    rw [← Module.End.mul_apply, ← pow_add, show n - 1 - i + i = n - 1 by omega,
      show j * n + i + (n - 1 - i) = j * n + (n - 1) by omega] at ht'
    exact ht'
  have lower : ∀ t ∈ s, z t ∈ H (l t) → z t = 0 := by
    intro t ht h
    unfold z
    rw [drop t ht h, map_zero]
  have total : ∑ t ∈ s, z t = 0 := by
    unfold s
    rw [sum_product_right]
    simpa only [z, map_sum, map_smul, Finset.smul_sum] using eq
  intro i hi
  apply B.joint
  intro j hj
  have hji : (j, i) ∈ s := mem_product.mpr ⟨mem_range.mpr hj, mem_range.mpr hi⟩
  apply drop _ hji
  rw [layers H B.mono s l inj z upper lower total _ hji]
  exact Submodule.zero_mem _

variable [MetricSpace V] (r : A → ℝ) (s : A)

theorem continuous_difference (D : Size V r) : Continuous (difference U s) := by
  rw [Metric.continuous_iff]
  intro x ε he
  refine ⟨ε / 2, half_pos he, ?_⟩
  intro y hy
  obtain ⟨a, ha, hr⟩ := D.exactSize (y - x)
  have h₁ := D.small a (U (y - x))
  rw [← map_smul, ha] at h₁
  have h₂ := D.small (s * a) (y - x)
  rw [mul_smul, ha, dist_comm] at h₂
  rw [← D.tr, ← map_sub]
  change dist (U (y - x) - s • (y - x)) 0 < ε
  rw [D.tr]
  rw [D.tr] at hr
  have ht := dist_triangle (U (y - x)) 0 (s • (y - x))
  linarith only [ht, h₁, h₂, hr, hy, D.product s a]

theorem density_of_sections [CompleteSpace V] (D : Size V r)
    (hb : Bijective (difference U s))
    (sel : ∀ δ : ℝ, 0 < δ → ∃ (n k : ℕ) (p : A) (w : ℕ → V) (F : ℕ → Submodule A V),
      Sections U F n k p w ∧ r p < δ ∧
      ∀ a : A, (∀ i < n, a * (s ^ i * p) = s ^ i * p) → 1 / 2 ≤ r a)
    {X : Set V} (hd : Dense X) : ∃ i : (ℕ → Bool) → X, Injective i := by
  refine density_of_towers U s r D ⟨?_⟩ (continuous_difference U r s D) hb hd
  intro δ hδ
  obtain ⟨n, k, p, w, F, B, hr, hlev⟩ := sel _ hδ
  refine ⟨n, p, ∑ j ∈ range k, w j, ?_, hr, independent U F B, hlev⟩
  rw [Finset.smul_sum]
  exact sum_congr rfl (fun j hj => B.fixed j (mem_range.mp hj))

#print axioms block_mass
#print axioms plenty
#print axioms layers
#print axioms independent
#print axioms continuous_difference
#print axioms density_of_sections

end Graviterra.ScalarBlocks
