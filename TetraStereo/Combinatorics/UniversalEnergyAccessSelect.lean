import TetraStereo.Combinatorics.UniversalEnergyAccessPath

/-!
# Continuous access to a boundary point

Finitely many path components in each ball suffice. Given points of
a set S approaching x, some path component of each smaller ball still
contains points of S approaching x. Iterating this choice produces
shrinking paths with matching endpoints. No local closedness is needed,
and x need not itself belong to the set being approached.
-/

namespace TetraStereo.Combinatorics.Universal.Energy

open Set Metric Topology Filter

variable {X : Type} [MetricSpace X] {K S : Set X} {x y : X} {r : ℝ}

namespace Access

/-- One path component still accumulates at x. The selected point
belongs to S, which may be smaller than the full allowed set. -/
theorem pick (hf : Finite (ZerothHomotopy (K ∩ ball x r : Set X)))
    (hsub : S ⊆ K) (hx : x ∈ closure S) (hr : 0 < r) :
    ∃ y ∈ S, y ∈ K ∩ ball x r ∧ x ∈ closure (pathComponentIn (K ∩ ball x r) y) := by
  let U := K ∩ ball x r
  let label : U → ZerothHomotopy U := Quotient.mk (pathSetoid U)
  let piece (i : ZerothHomotopy U) := {z | z ∈ S ∧ ∃ hz : z ∈ U, label ⟨z,hz⟩ = i}
  have cov : ball x r ∩ S ⊆ ⋃ i, piece i := by
    rintro z ⟨hz,hs⟩
    have hu : z ∈ U := ⟨hsub hs,hz⟩
    exact mem_iUnion.mpr ⟨label ⟨z,hu⟩,hs,hu,rfl⟩
  have acc : x ∈ closure (⋃ i, piece i) :=
    closure_mono cov (isOpen_ball.inter_closure ⟨mem_ball_self hr,hx⟩)
  rw [closure_iUnion_of_finite] at acc
  obtain ⟨i,hi⟩ := mem_iUnion.mp acc
  obtain ⟨y,hy,hyU,he⟩ := closure_nonempty_iff.mp (show (closure (piece i)).Nonempty from ⟨x,hi⟩)
  refine ⟨y,hy,hyU,closure_mono ?_ hi⟩
  rintro z ⟨_,hz,hz'⟩
  apply (joinedIn_iff_joined hyU hz).mpr
  exact Quotient.exact (he.trans hz'.symm)

private noncomputable def radius (r : ℝ) (n : ℕ) := r * (1 / ((n : ℝ)+1))

/-- Any point y in a path component accumulating at x is accessible
from x by a path staying in the ball and in K for every positive time. -/
theorem access (hf : ∀ s : ℝ, 0 < s → Finite (ZerothHomotopy (K ∩ ball x s : Set X)))
    (hr : 0 < r) (hy : y ∈ K ∩ ball x r)
    (ha : x ∈ closure (pathComponentIn (K ∩ ball x r) y)) :
    ∃ γ : Path x y, ∀ t ≠ 0, γ t ∈ K ∩ ball x r := by
  have pos (n : ℕ) : 0 < radius r n := by unfold radius; positivity
  have le (n : ℕ) : radius r n ≤ r := by
    rw [radius,← mul_div_assoc,mul_one]
    exact div_le_self hr.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  have lim : Tendsto (radius r) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := r)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let U (n : ℕ) := K ∩ ball x (radius r n)
  let A (n : ℕ) := {z : X // z ∈ U n ∧ x ∈ closure (pathComponentIn (U n) z)}
  have U0 : U 0 = K ∩ ball x r := by simp [U,radius]
  let start : A 0 := ⟨y,by rw [U0]; exact ⟨hy,ha⟩⟩
  have step (n : ℕ) (z : A n) : ∃ w : A (n+1), JoinedIn (U n) z.val w.val := by
    have sub : pathComponentIn (U n) z.val ⊆ K := pathComponentIn_subset.trans inter_subset_left
    obtain ⟨w,hw,hwU,hwc⟩ := pick (hf _ (pos (n+1))) sub z.property.2 (pos (n+1))
    exact ⟨⟨w,hwU,hwc⟩,hw⟩
  choose next hn using step
  let q : ∀ n, A n := Nat.rec start next
  let p : ℕ → X := fun n => (q n).val
  have links (n : ℕ) :
      JoinedIn ((K ∩ ball x r) ∩ ball x (radius r n)) (p n) (p (n+1)) :=
    (hn n (q n)).mono fun _ h => ⟨⟨h.1,ball_subset_ball (le n) h.2⟩,h.2⟩
  exact join_shrinking lim links

end Access

/-- Continuous curve selection at a limit point under a purely local
finiteness assumption. The selected path stays in the prescribed ball. -/
theorem curve_selection_of_finite_balls
    (hf : ∀ s : ℝ, 0 < s → Finite (ZerothHomotopy (K ∩ ball x s : Set X)))
    (hx : x ∈ closure K) (hr : 0 < r) :
    ∃ y ∈ K ∩ ball x r, ∃ γ : Path x y, ∀ t ≠ 0, γ t ∈ K ∩ ball x r := by
  obtain ⟨y,_,hy,ha⟩ := Access.pick (hf _ hr) (Subset.refl K) hx hr
  exact ⟨y,hy,Access.access hf hr hy ha⟩

assert_kernel_only Access.pick
assert_kernel_only Access.access
assert_kernel_only curve_selection_of_finite_balls

end TetraStereo.Combinatorics.Universal.Energy
