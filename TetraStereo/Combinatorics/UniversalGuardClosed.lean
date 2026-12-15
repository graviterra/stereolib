import TetraStereo.KernelOnly
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Exact tests by arbitrarily fine grids

A positive answer projects a closed relation over a compact space of
witnesses. A negative answer excludes a witness for an open relation.
Arbitrary intersections of such answers are closed. The witnesses may
vary by request and by parameter. No continuous selection is required.

A failed closed condition on a box fails somewhere on every sufficiently
fine grid. The proof rounds each normalized coordinate down independently,
using a common mesh denominator. Fixed coordinates need no division.
-/

namespace TetraStereo.Combinatorics.Universal.Guard
open Set Filter
open scoped Topology

section Projection
variable {P X Y A B : Type} [TopologicalSpace P] [TopologicalSpace X] [TopologicalSpace Y]

def admits (R : P → X → Prop) : Set P := {p | ∃ x, R p x}

omit [TopologicalSpace P] [TopologicalSpace X] in
theorem admits_eq (R : P → X → Prop) :
    admits R = Prod.fst '' {z : P × X | R z.1 z.2} := by
  ext p
  constructor
  · rintro ⟨x,h⟩
    exact ⟨(p,x),h,rfl⟩
  rintro ⟨⟨p,x⟩,h,rfl⟩
  exact ⟨x,h⟩

theorem closed_admits [CompactSpace X] {R : P → X → Prop}
    (h : IsClosed {z : P × X | R z.1 z.2}) : IsClosed (admits R) := by
  rw [admits_eq]
  exact isClosedMap_fst_of_compactSpace _ h

theorem closed_restricted {R : P → X → Prop} {K : Set X}
    (hk : IsCompact K) (h : IsClosed {z : P × X | R z.1 z.2}) :
    IsClosed {p | ∃ x ∈ K, R p x} := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  have e : {p | ∃ x ∈ K, R p x} = admits (fun p (x : K) => R p x) := by
    ext
    simp [admits]
  rw [e]
  exact closed_admits (h.preimage
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))

theorem open_admits {R : P → Y → Prop}
    (h : IsOpen {z : P × Y | R z.1 z.2}) : IsOpen (admits R) := by
  rw [admits_eq]
  exact isOpenMap_fst _ h

def passes (R : A → P → X → Prop) (S : B → P → Y → Prop) : Set P :=
  {p | (∀ i, ∃ x, R i p x) ∧ (∀ j, ¬∃ y, S j p y)}

theorem closed_passes [CompactSpace X] {R : A → P → X → Prop} {S : B → P → Y → Prop}
    (hr : ∀ i, IsClosed {z : P × X | R i z.1 z.2})
    (hs : ∀ j, IsOpen {z : P × Y | S j z.1 z.2}) : IsClosed (passes R S) := by
  have e : passes R S = (⋂ i, admits (R i)) ∩ (⋂ j, (admits (S j))ᶜ) := by
    ext
    simp [passes,admits]
  rw [e]
  exact (isClosed_iInter fun i => closed_admits (hr i)).inter
    (isClosed_iInter fun j => (open_admits (hs j)).isClosed_compl)

end Projection

section Grid
variable {I : Type} {l u : I → ℝ} {C : Set (I → ℝ)}

noncomputable def point (l u : I → ℝ) (n : ℕ) (k : I → ℕ) (i : I) :=
  l i + (u i - l i) * ((k i : ℝ) / n)

def grid (l u : I → ℝ) (n : ℕ) : Set (I → ℝ) :=
  {x | ∃ k, (∀ i, k i ≤ n) ∧ point l u n k = x}

theorem grid_subset (h : l ≤ u) {n : ℕ} (hn : 0 < n) : grid l u n ⊆ Icc l u := by
  rintro _ ⟨k,hk,rfl⟩
  have e (i : I) : point l u n k i ∈ Icc (l i) (u i) := by
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
    have a := sub_nonneg.mpr (h i)
    have b : (k i : ℝ) / n ≤ 1 := (div_le_one hn').mpr (Nat.cast_le.mpr (hk i))
    unfold point
    exact ⟨le_add_of_nonneg_right
      (mul_nonneg a (div_nonneg (Nat.cast_nonneg _) hn'.le)),
      by linarith only [mul_le_of_le_one_right a b]⟩
  exact ⟨fun i => (e i).1,fun i => (e i).2⟩

private theorem coordinate {a b x : ℝ} (h : x ∈ Icc a b) :
    ∃ t : ℝ, t ∈ Icc (0:ℝ) 1 ∧ a + (b-a)*t = x := by
  rcases (h.1.trans h.2).eq_or_lt with rfl|lt
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by simpa using (le_antisymm h.1 h.2)⟩
  have pos := sub_pos.mpr lt
  refine ⟨(x-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr h.1) pos.le,
    (div_le_one pos).mpr (sub_le_sub_right h.2 a)⟩,?_⟩
  rw [mul_div_cancel₀ _ pos.ne',add_sub_cancel]

theorem approximate {x : I → ℝ} (hx : x ∈ Icc l u) :
    ∃ f : ℕ → I → ℝ, (∀ n, f n ∈ grid l u n) ∧ Tendsto f atTop (𝓝 x) := by
  choose t bounds eq using fun i => coordinate (show x i ∈ Icc (l i) (u i) from
    ⟨hx.1 i,hx.2 i⟩)
  let k (n : ℕ) (i : I) := ⌊t i * n⌋₊
  refine ⟨fun n => point l u n (k n),fun n => ⟨k n,fun i =>
    Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (bounds i).2),rfl⟩,?_⟩
  apply tendsto_pi_nhds.mpr
  intro i
  have lim : Tendsto (fun n => (k n i : ℝ) / n) atTop (𝓝 (t i)) :=
    (tendsto_nat_floor_mul_div_atTop (bounds i).1).comp tendsto_natCast_atTop_atTop
  rw [← eq i]
  exact tendsto_const_nhds.add (tendsto_const_nhds.mul lim)

theorem grid_iff (h : l ≤ u) (hc : IsClosed C) :
    Icc l u ⊆ C ↔ ∃ᶠ n in atTop, grid l u n ⊆ C := by
  constructor
  · intro a
    exact ((eventually_gt_atTop 0).mono fun _ hn => (grid_subset h hn).trans a).frequently
  intro g x hx
  obtain ⟨f,hf,t⟩ := approximate hx
  exact hc.mem_of_frequently_of_tendsto (g.mono fun n hn => hn (hf n)) t

theorem eventual_failure (hc : IsClosed C) {x : I → ℝ} (hx : x ∈ Icc l u) (bad : x ∉ C) :
    ∀ᶠ n in atTop, ∃ y ∈ grid l u n, y ∉ C := by
  obtain ⟨f,hf,t⟩ := approximate hx
  exact (t.eventually (hc.isOpen_compl.mem_nhds bad)).mono
    fun n hn => ⟨f n,hf n,hn⟩

theorem rational_iff (a b : I → ℚ) (hc : IsClosed C) :
    Icc (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ⊆ C ↔
      ∀ q ∈ Icc a b, (fun i => (q i : ℝ)) ∈ C := by
  have cast (q : I → ℚ) : (fun i => (q i : ℝ)) ∈
      Icc (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) ↔ q ∈ Icc a b :=
    and_congr (forall_congr' fun _ => Rat.cast_le) (forall_congr' fun _ => Rat.cast_le)
  constructor
  · exact fun h q hq => h ((cast q).mpr hq)
  intro hr x hx
  have nonempty := hx.1.trans hx.2
  refine (grid_iff nonempty hc).mpr ?_ hx
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn y hy
  have mem := grid_subset nonempty hn hy
  obtain ⟨k,_,rfl⟩ := hy
  let q (i : I) := a i + (b i - a i) * ((k i : ℚ) / n)
  have eq : point (fun i => (a i : ℝ)) (fun i => (b i : ℝ)) n k =
      fun i => (q i : ℝ) := by
    ext
    simp [point,q]
  rw [eq] at mem ⊢
  exact hr q ((cast q).mp mem)

/-- Each mesh may choose a different center. Compactness and joint
closedness still recover one center that works at every offset. -/
theorem moving_iff {P : Type} [TopologicalSpace P] {K : Set P}
    {R : P → (I → ℝ) → Prop} (h : l ≤ u) (hk : IsCompact K)
    (hc : IsClosed {z : P × (I → ℝ) | R z.1 z.2}) :
    (∃ p ∈ K, ∀ x ∈ Icc l u, R p x) ↔
      ∃ᶠ n in atTop, ∃ p ∈ K, ∀ x ∈ grid l u n, R p x := by
  constructor
  · rintro ⟨p,hp,ok⟩
    exact ((eventually_gt_atTop 0).mono fun _ hn =>
      ⟨p,hp,fun x hx => ok x (grid_subset h hn hx)⟩).frequently
  intro meshes
  choose n hn center mem ok using frequently_atTop.mp meshes
  have tn : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  obtain ⟨p,hp,cl⟩ := hk.exists_mapClusterPt_of_frequently
    (f := center) ((Eventually.of_forall (f := atTop) mem).frequently)
  refine ⟨p,hp,fun x hx => ?_⟩
  by_contra bad
  obtain ⟨f,hf,t⟩ := approximate hx
  have near : {z : P × (I → ℝ) | R z.1 z.2}ᶜ ∈ 𝓝 (p,x) :=
    hc.isOpen_compl.mem_nhds bad
  obtain ⟨U,a,V,b,sub⟩ := mem_nhds_prod_iff.mp near
  have hits := mapClusterPt_iff_frequently.mp cl U a
  obtain ⟨i,hi,hv⟩ := (hits.and_eventually ((t.comp tn).eventually b)).exists
  exact sub (show (center i,f (n i)) ∈ U ×ˢ V from ⟨hi,hv⟩) (ok i _ (hf _))

theorem centers_iff {K : Set (I → ℝ)} (h : l ≤ u) (hk : IsCompact K)
    (hc : IsClosed C) :
    (∃ p ∈ K, ∀ x ∈ Icc l u, p + x ∈ C) ↔
      ∃ᶠ n in atTop, ∃ p ∈ K, ∀ x ∈ grid l u n, p + x ∈ C :=
  moving_iff (R := fun p x => p + x ∈ C) h hk
    (hc.preimage (continuous_fst.add continuous_snd))

end Grid

assert_kernel_only closed_admits
assert_kernel_only closed_restricted
assert_kernel_only open_admits
assert_kernel_only closed_passes
assert_kernel_only grid_subset
assert_kernel_only approximate
assert_kernel_only grid_iff
assert_kernel_only eventual_failure
assert_kernel_only rational_iff
assert_kernel_only moving_iff
assert_kernel_only centers_iff
end TetraStereo.Combinatorics.Universal.Guard
