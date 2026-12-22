import TetraStereo.Engine.RingRotorSplitConcaveSlope
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Infinite and varying schedules
Both supporting inequalities pass to an arbitrary finite-valued pointwise limit
by compactness at a single scale. For an infinite schedule the first positive
displacement budget at the first row suffices to bound all prefixes. More
generally a bound at a single positive multiplier suffices.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace TetraStereo.Engine.RingSaddle.Bridge.Scale

variable {g : ℝ → ℝ} {a t : ℝ} {z : ℕ → ℝ × ℝ}

theorem shape_limit {f : ℕ → ℝ → ℝ} (hf : ∀ n, Shape (f n))
    (hg : ∀ u > 0, Tendsto (fun n => f n u) atTop (𝓝 (g u))) : Shape g := by
  intro t ht
  choose p hp using fun n => hf n t ht
  obtain ⟨M,hM⟩ := (hg t ht).bddAbove_range
  have hmem : ∀ n, p n ∈ Icc 0 M :=
    fun n => ⟨(hp n).nonneg,(hp n).le.trans (hM (mem_range_self n))⟩
  obtain ⟨b,hb,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq hmem
  have hsub (u : ℝ) (hu : 0 < u) :
      Tendsto (fun n => f (φ n) u) atTop (𝓝 (g u)) := (hg u hu).comp hφ.tendsto_atTop
  have hs := hsub t ht
  refine ⟨b,hb.1,le_of_tendsto_of_tendsto' hlim hs (fun n => (hp (φ n)).le),?_,?_⟩
  · intro u hu
    exact le_of_tendsto_of_tendsto' (hsub u hu) (hs.add (hlim.mul_const (u/t-1)))
      (fun n => (hp (φ n)).upper u hu)
  · intro u hu v w
    exact le_of_tendsto_of_tendsto' (((hs.const_mul 2).mul_const v).mul_const w)
      (((hs.add (hlim.mul_const (t/u-1))).mul_const (v^2)).add
        ((hsub u hu).mul_const (w^2))) (fun n => (hp (φ n)).lower u hu v w)

def prefixValue (a : ℝ) (z : ℕ → ℝ × ℝ) (n : ℕ) :=
  value a ((List.range n).map z)

def total (a : ℝ) (z : ℕ → ℝ × ℝ) (t : ℝ) := ⨆ n, prefixValue a z n t

private theorem valid {n : ℕ} (hz : ∀ i, 0 ≤ (z i).2) :
    ∀ q ∈ (List.range n).map z, 0 ≤ q.2 := by
  intro q hq
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact hz i

theorem prefix_shape (a : ℝ) (hz : ∀ i, 0 ≤ (z i).2) (n : ℕ) :
    Shape (prefixValue a z n) := finite_shape a (valid hz)

private theorem value_append (a : ℝ) {xs ys : List (ℝ × ℝ)}
    (hx : ∀ q ∈ xs, 0 ≤ q.2) (hy : ∀ q ∈ ys, 0 ≤ q.2) (ht : 0 < t) :
    value a xs t ≤ value a (xs ++ ys) t := by
  induction xs with
  | nil => exact nonneg a hy ht
  | cons p xs ih =>
    rcases p with ⟨r,e⟩
    have he : 0 ≤ e := hx _ (List.mem_cons_self ..)
    have hz : ∀ q ∈ xs, 0 ≤ q.2 := fun q hq => hx _ (List.mem_cons_of_mem _ hq)
    change step a (e/t) r (value a xs t) ≤ step a (e/t) r (value a (xs ++ ys) t)
    rcases he.eq_or_lt with rfl|he
    · rw [zero_div,step_zero,step_zero]
      exact add_le_add_right (mul_le_mul_of_nonneg_left (ih hz) (sq_nonneg _)) _
    · exact Mirror.step_mono (div_pos he ht) (nonneg a hz ht) (ih hz)

theorem prefix_mono (a : ℝ) (hz : ∀ i, 0 ≤ (z i).2) (ht : 0 < t) :
    Monotone fun n => prefixValue a z n t := by
  apply monotone_nat_of_le_succ
  intro n
  unfold prefixValue
  rw [List.range_succ,List.map_append]
  exact value_append a (valid hz) (by simp [hz]) ht

theorem prefix_bounded (a : ℝ) (hz : ∀ i, 0 ≤ (z i).2) (he : 0 < (z 0).2)
    (ht : 0 < t) : BddAbove (range fun n => prefixValue a z n t) := by
  refine ⟨a^2 + (z 0).1^2 / ((z 0).2 / t),?_⟩
  rintro _ ⟨n,rfl⟩
  cases n with
  | zero =>
    change (0:ℝ) ≤ _
    positivity
  | succ n =>
    let y := fun i => z (i+1)
    have hs := nonneg a (valid (n := n) (z := y) (fun i => hz (i+1))) ht
    have h := (step_minimum a (z 0).1 1 (div_pos he ht) hs).2 (mem_range_self 0)
    change prefixValue a z (n+1) t ≤ _
    rw [prefixValue,List.range_succ_eq_map,List.map_cons,List.map_map]
    simpa [cost] using h

theorem prefix_limit_of_bound (a : ℝ) (hz : ∀ i, 0 ≤ (z i).2)
    (hb : BddAbove (range fun n => prefixValue a z n 1)) (ht : 0 < t) :
    Tendsto (fun n => prefixValue a z n t) atTop (𝓝 (total a z t)) := by
  apply tendsto_atTop_ciSup (prefix_mono a hz ht)
  obtain ⟨M,hM⟩ := hb
  refine ⟨M + M*t,?_⟩
  rintro _ ⟨n,rfl⟩
  have hi : prefixValue a z n 1 ≤ M := hM (mem_range_self n)
  obtain ⟨p,hp⟩ := prefix_shape a hz n 1 one_pos
  have he := hp.upper t ht
  rw [div_one] at he
  linarith only [hi,he,hp.nonneg,mul_le_mul_of_nonneg_right (hp.le.trans hi) ht.le]

theorem total_of_bound (a : ℝ) (hz : ∀ i, 0 ≤ (z i).2)
    (hb : BddAbove (range fun n => prefixValue a z n 1)) :
    Shape (total a z) :=
  shape_limit (prefix_shape a hz) fun _ => prefix_limit_of_bound a hz hb

theorem total_shape (a : ℝ) (hz : ∀ i, 0 ≤ (z i).2) (he : 0 < (z 0).2) :
    Shape (total a z) := total_of_bound a hz (prefix_bounded a hz he one_pos)

assert_kernel_only shape_limit
assert_kernel_only total_of_bound
assert_kernel_only total_shape
end TetraStereo.Engine.RingSaddle.Bridge.Scale
end
