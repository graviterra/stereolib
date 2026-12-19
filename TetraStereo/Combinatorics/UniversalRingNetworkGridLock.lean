import TetraStereo.Combinatorics.UniversalRingNetworkGridGroup
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Orthogonal direction spaces force one of the two reversals

The squared edge data have zero alternating sums on every four-cycle.
Hence all differences on one side are perpendicular to all differences
on the other. In three dimensions one side lies on a line. Its pairs
equidistant from a single opposite site must share a midpoint.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.Grid
open HexagonStrip Flex Site Equiv
open scoped InnerProductSpace

private theorem line_pair {L : Submodule ℝ V} (dim : Module.finrank ℝ L ≤ 1)
    {x y r : V} (ne : x ≠ y) (mem : x-y ∈ L)
    (eq : ‖x-r‖^2 = ‖y-r‖^2) :
    ∀ z ∈ L, ⟪z,x+y-(r+r)⟫_ℝ = 0 := by
  have sub := (Submodule.span_singleton_le_iff_mem (x-y) L).mpr mem
  have e := Submodule.eq_of_le_of_finrank_le sub
    (by rw [finrank_span_singleton (sub_ne_zero.mpr ne)]; exact dim)
  rw [← e,← Submodule.mem_orthogonal,Submodule.mem_orthogonal_singleton_iff_inner_right]
  simp only [norm_sub_sq_real] at eq
  simp only [inner_sub_left,inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq]
  rw [real_inner_comm y x]
  linarith only [eq]

variable {q : Site → V}

private theorem reversal (lock : Locked Bond base q) (inj : Function.Injective q)
    (k : Bool) (g : Perm Site) (t : Site) (opp : side t ≠ k)
    (go : ∀ i, side (g i) = side i)
    (move : ∀ i, side i = k ↔ g i ≠ i)
    (ed : ∀ i j, Bond i j → sq (g i) (g j) = sq i j)
    (L : Submodule ℝ V) (dim : Module.finrank ℝ L ≤ 1)
    (mem : ∀ i j, side i = k → side j = k → q i-q j ∈ L) :
    Preserved (table q) g := by
  have edge' (i j : Site) (h : side i ≠ side j) : table q (g i,g j) = table q (i,j) := by
    have b : Bond i j := by simpa [Bond,edge]
    have b' : Bond (g i) (g j) := by simpa [Bond,edge,go]
    exact (lock _ _ b').trans ((base_sq _ _).trans
      ((congrArg Nat.cast (ed _ _ b)).trans ((base_sq _ _).symm.trans (lock _ _ b).symm)))
  have line (i : Site) (h : side i = k) : ∀ z ∈ L, ⟪z,q (g i)+q i-(q t+q t)⟫_ℝ = 0 := by
    apply line_pair dim (inj.ne ((move i).mp h)) (mem _ _ ((go i).trans h) h)
    have l := edge' i t (by rw [h]; exact opp.symm)
    rw [not_ne_iff.mp (mt (move t).mpr opp)] at l
    exact l
  intro i j
  by_cases same : side i = side j
  swap
  · exact edge' i j same
  by_cases hi : side i = k
  swap
  · rw [not_ne_iff.mp (mt (move i).mpr hi),
      not_ne_iff.mp (mt (move j).mpr (by rw [← same]; exact hi))]
  have hj := same.symm.trans hi
  let z := (q (g i)-q (g j))+(q i-q j)
  have hz : z ∈ L := L.add_mem (mem _ _ ((go i).trans hi) ((go j).trans hj)) (mem _ _ hi hj)
  have zero : z = 0 := by
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    have e : (q (g i)+q i-(q t+q t)) - (q (g j)+q j-(q t+q t)) = z := by
      unfold z
      abel
    have diff : ⟪z,(q (g i)+q i-(q t+q t)) - (q (g j)+q j-(q t+q t))⟫_ℝ = 0 := by
      rw [inner_sub_right,line i hi z hz,line j hj z hz,sub_self]
    rwa [e] at diff
  simp only [table,eq_neg_of_add_eq_zero_left zero,norm_neg]

/-- In every realization one complete set of four neighbours lies
on a line. This limits the chemical interpretation of the example. -/
theorem direction_split (lock : Locked Bond base q) :
    ∃ (k : Bool) (L : Submodule ℝ V), Module.finrank ℝ L ≤ 1 ∧
      ∀ i j, side i = k → side j = k → q i-q j ∈ L := by
  let D := {z : V | ∃ i j, side i = false ∧ side j = false ∧ z = q i - q j}
  let L := Submodule.span ℝ D
  have left (i j : Site) (hi : side i = false) (hj : side j = false) :
      q i-q j ∈ L := Submodule.subset_span ⟨i,j,hi,hj,rfl⟩
  have right (m n : Site) (hm : side m = true) (hn : side n = true) :
      q m-q n ∈ Lᗮ := by
    suffices sub : L ≤ (Submodule.span ℝ {q m-q n})ᗮ by
      exact (L.mem_orthogonal _).mpr fun _ hz =>
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp (sub hz)
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,hi,hj,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    have len (x y : Site) (hx : side x = false) (hy : side y = true) :
        ‖q x-q y‖^2 = (sq x y : ℝ) :=
      (lock x y (by simp [Bond,edge,hx,hy])).trans (base_sq _ _)
    have sums : ∀ x y l w, side x = false → side y = false → side l = true → side w = true →
        sq x l + sq y w = sq x w + sq y l := by decide
    have total : ‖q i-q m‖^2 + ‖q j-q n‖^2 = ‖q i-q n‖^2 + ‖q j-q m‖^2 := by
      rw [len i m hi hm,len j n hj hn,len i n hi hn,len j m hj hm]
      exact_mod_cast sums i j m n hi hj hm hn
    simp only [norm_sub_sq_real] at total
    simp only [inner_sub_left,inner_sub_right]
    linarith only [total]
  have dim : Module.finrank ℝ L + Module.finrank ℝ Lᗮ = 3 := by
    rw [L.finrank_add_finrank_orthogonal]
    simp [V]
  by_cases low : Module.finrank ℝ L ≤ 1
  · exact ⟨false,L,low,left⟩
  exact ⟨true,Lᗮ,by omega,right⟩

theorem branch (lock : Locked Bond base q) (inj : Function.Injective q) :
    Preserved (table q) A ∨ Preserved (table q) B := by
  obtain ⟨k,L,dim,mem⟩ := direction_split lock
  cases k
  · exact .inl (reversal lock inj false A c (by decide) (by decide) (by decide)
      (by decide) L dim mem)
  exact .inr (reversal lock inj true B a (by decide) (by decide) (by decide)
    (by decide) L dim mem)

theorem unavoidable {E : Table Site} (e : E ∈ family Bond (table base)) :
    A ∈ mask E ∨ B ∈ mask E := by
  obtain ⟨_,⟨q,inj,rfl⟩,lock⟩ := e
  exact branch lock inj

assert_kernel_only direction_split
assert_kernel_only branch
assert_kernel_only unavoidable

end TetraStereo.Combinatorics.RingBoundary.Network.Grid
