import TetraStereo.Combinatorics.UniversalEnergyTopology
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Generic centres distinguish compact sets by their minimum squared distances

We use the supplied coordinate list literally. Repeating an index gives
it a larger positive weight. Perturb a centre towards a minimizer on the
union of two disjoint compact sets. The squared distance difference then
increases by a strictly positive term for every point of the other set.
This also works when either or both minimizing sets are infinite.
-/

namespace TetraStereo.Combinatorics.Universal.Energy.ComponentCount

open Set Filter Topology

variable {α : Type} (xs : List α)

noncomputable def q (c x : α → ℝ) : ℝ := delta (xs.map Expr.var) c x

theorem q_cons (i : α) (c x : α → ℝ) :
    q (i::xs) c x = (c i - x i)^2 + q xs c x := delta_cons _ _ _ _

theorem q_continuous {T : Type} [TopologicalSpace T] {u v : T → α → ℝ}
    (hu : Continuous u) (hv : Continuous v) : Continuous (fun t => q xs (u t) (v t)) := by
  induction xs with
  | nil => simp [q,delta]; exact continuous_const
  | cons i xs ih =>
    simp only [q_cons]
    exact (((continuous_apply i).comp hu).sub ((continuous_apply i).comp hv)).pow 2 |>.add ih

theorem q_pos (full : ∀ i, i ∈ xs) {x y : α → ℝ} (ne : x ≠ y) : 0 < q xs x y := by
  refine lt_of_le_of_ne (delta_nonneg _ _ _) fun h => ne ?_
  funext i
  have le := term_le_delta (xs.map Expr.var) x y (.var i) (List.mem_map_of_mem (full i))
  change (x i - y i)^2 ≤ q xs x y at le
  rw [← h] at le
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _)))

noncomputable def towards (c x : α → ℝ) (t : ℝ) (i : α) := (1-t) * c i + t * x i

theorem perturb (c x y : α → ℝ) (t : ℝ) :
    q xs (towards c x t) y - q xs (towards c x t) x =
      (1-t) * (q xs c y - q xs c x) + t * q xs x y := by
  induction xs with
  | nil => simp [q,delta]
  | cons i xs ih =>
    simp only [q_cons]
    calc
      _ = (q xs (towards c x t) y - q xs (towards c x t) x) +
          ((towards c x t i - y i)^2 - (towards c x t i - x i)^2) := by ring
      _ = _ := by rw [ih]; unfold towards; ring

def wins (A B : Set (α → ℝ)) := {c | ∃ x ∈ A, ∀ y ∈ B, q xs c x < q xs c y}

theorem wins_open (A : Set (α → ℝ)) {B : Set (α → ℝ)} (hb : IsCompact B) :
    IsOpen (wins xs A B) := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨x,hx,better⟩
  have near : ∀ᶠ z in 𝓝 c, ∀ y ∈ B, q xs z x < q xs z y := by
    apply hb.eventually_forall_of_forall_eventually
    intro y hy
    exact (isOpen_lt (q_continuous xs continuous_fst (continuous_const (y := x)))
      (q_continuous xs continuous_fst continuous_snd)).mem_nhds (better y hy)
  exact near.mono fun _ h => ⟨x,hx,h⟩

theorem wins_near (full : ∀ i, i ∈ xs) {A B U : Set (α → ℝ)}
    (hd : Disjoint A B) (ho : IsOpen U) {c x : α → ℝ} (hc : c ∈ U)
    (hx : x ∈ A) (low : ∀ y ∈ B, q xs c x ≤ q xs c y) :
    ∃ z ∈ U, z ∈ wins xs A B := by
  have ht : Continuous (towards c x) := by
    apply continuous_pi
    intro i
    unfold towards
    fun_prop
  have hz : towards c x 0 = c := by funext i; simp [towards]
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), towards c x t ∈ U :=
    mem_nhdsWithin_of_mem_nhds ((ho.preimage ht).mem_nhds (by rwa [mem_preimage,hz]))
  obtain ⟨t,htU,ht0,ht1⟩ := (ev.and (eventually_mem_set.mpr
    (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)))).exists
  refine ⟨_,htU,x,hx,fun y hy => sub_pos.mp ?_⟩
  rw [perturb]
  have ne : x ≠ y := fun e => disjoint_left.mp hd hx (e ▸ hy)
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht1.le) (sub_nonneg.mpr (low y hy)))
    (mul_pos ht0 (q_pos xs full ne))

theorem wins_dense (full : ∀ i, i ∈ xs) {A B : Set (α → ℝ)}
    (ha : IsCompact A) (hb : IsCompact B) (na : A.Nonempty) (hd : Disjoint A B) :
    Dense (wins xs A B ∪ wins xs B A) := by
  rw [dense_iff_inter_open]
  rintro U ho ⟨c,hc⟩
  obtain ⟨x,hx,low⟩ := (ha.union hb).exists_isMinOn (na.mono subset_union_left)
    (continuous_delta (xs.map Expr.var) c).continuousOn
  rcases hx with h|h
  · obtain ⟨z,hz,hw⟩ := wins_near xs full hd ho hc h fun _ hy => low (Or.inr hy)
    exact ⟨z,hz,Or.inl hw⟩
  obtain ⟨z,hz,hw⟩ := wins_near xs full hd.symm ho hc h fun _ hy => low (Or.inl hy)
  exact ⟨z,hz,Or.inr hw⟩

/-- Simultaneously separate a countable disjoint compact family. -/
theorem generic_centres [Fintype α] (full : ∀ i, i ∈ xs) {ι : Type} [Countable ι]
    (A : ι → Set (α → ℝ)) (compact : ∀ i, IsCompact (A i)) (ne : ∀ i, (A i).Nonempty)
    (disj : ∀ i j, i ≠ j → Disjoint (A i) (A j)) :
    Dense {c | ∀ i j, i ≠ j →
      c ∈ wins xs (A i) (A j) ∪ wins xs (A j) (A i)} := by
  let P := {ij : ι × ι // ij.1 ≠ ij.2}
  let S (ij : P) := wins xs (A ij.val.1) (A ij.val.2) ∪ wins xs (A ij.val.2) (A ij.val.1)
  have h : Dense (⋂ ij : P, S ij) :=
    dense_iInter_of_isOpen (fun _ => (wins_open xs _ (compact _)).union (wins_open xs _ (compact _)))
      fun ij => wins_dense xs full (compact _) (compact _) (ne _) (disj _ _ ij.property)
  exact h.mono fun _ hc i j hne => mem_iInter.mp hc ⟨(i,j),hne⟩

assert_kernel_only perturb
assert_kernel_only wins_dense
assert_kernel_only generic_centres

end TetraStereo.Combinatorics.Universal.Energy.ComponentCount
