import TetraStereo.Engine.RingRotorSplitProfileNewCentered

/-!
# A value-only certificate for all marked roots on a window

Half roots are in bijection with disjoint comparison intervals when the
remaining points are certified by one short secant each. The certificate
contains no slope assumptions and also covers zero comparison intervals.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse

variable {K : Curve} {x h d : ℝ}

/-- At a single location the slope differs from a forward secant by at most
half the step length, independently of the clock and record length. -/
theorem Admissible.secant (hk : Admissible K) (x : ℝ) (hh : 0 < h) :
    |slope K x - (energy K (x+h)-energy K x)/h| ≤ h/2 := by
  have hd : Differentiable ℝ (energy K) :=
    fun y => (energy_analytic hk.analytic hk.positive y).differentiableAt
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_slope (energy K) (lt_add_of_pos_right x hh)
    hd.continuous.continuousOn hd.differentiableOn
  rw [add_sub_cancel_left] at he
  rw [← he, abs_sub_comm]
  have hb := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := slope K) (fun y _ => (hk.analytic_slope y).differentiableAt)
    (C := 1/2) (fun y _ => by
      rw [Real.norm_eq_abs]
      obtain ⟨hl,hu⟩ := hk.speed y
      exact abs_le.mpr ⟨by linarith [sq_nonneg (slope K y-1/2)],
        by linarith [sq_nonneg (slope K y-1/2)]⟩)
    (mem_univ x) (mem_univ z)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hz.1)] at hb
  exact hb.trans (by linarith [hz.2])

def Plateau (K : Curve) (x d : ℝ) :=
  ∃ h : ℝ, 0 < h ∧ ((energy K (x+h)-energy K x)/h + h/2 < d ∨
    1-d < (energy K (x+h)-energy K x)/h - h/2)

theorem Plateau.excludes (hp : Plateau K x d) (hk : Admissible K) :
    slope K x < d ∨ 1-d < slope K x := by
  obtain ⟨h,hh,he⟩ := hp
  have hs := abs_le.mp (hk.secant x hh)
  rcases he with hl|hu
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem marked_roots {ι : Type*} [Finite ι] {a b : ℝ} (up : ι → Bool)
    (l u c m : ι → ℝ) (hk : Admissible K) (hs : Source K)
    (hh : 0 < h) (hh' : h ≤ 1) (he : tolerance h ≤ 1/16)
    (hi : ∀ i, Icc (l i) (u i) ⊆ Icc a b)
    (ha : ∀ i, l i ≤ c i-1) (hb : ∀ i, c i+1 ≤ u i)
    (hj : ∀ i j, i ≠ j → Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hm : ∀ i, Matches K (up i) (c i) (m i) (l i) (u i+2) (h^4))
    (hp : ∀ y ∈ Icc a b, (∀ i, y ∉ Icc (l i) (u i)) → Plateau K y (1/2)) :
    ∃ r : ι → ℝ, Function.Injective r ∧
      {y ∈ Icc a b | slope K y = 1/2} = Set.range r ∧
      {y ∈ Icc a b | slope K y = 1/2}.ncard = Nat.card ι ∧
      ∀ i, r i ∈ Icc (l i) (u i) ∧ |r i-c i| ≤ 4*tolerance h ∧
        1/8 ≤ (if up i then deriv (slope K) (r i) else -deriv (slope K) (r i)) := by
  classical
  choose r hr hroot hspeed hdist huniq using
    fun i => (hm i).half hs hh hh' he (ha i) (hb i)
  have hinj : Function.Injective r := by
    intro i j heq
    by_contra hne
    exact Set.disjoint_left.mp (hj i j hne) (hr i) (heq.symm ▸ hr j)
  have hrange : {y ∈ Icc a b | slope K y = 1/2} = Set.range r := by
    ext y
    constructor
    · rintro ⟨hy,hy'⟩
      by_cases hex : ∃ i, y ∈ Icc (l i) (u i)
      · obtain ⟨i,h⟩ := hex
        exact ⟨i,(huniq i y h hy').symm⟩
      · have hexc := (hp y hy (not_exists.mp hex)).excludes hk
        rcases hexc with h|h <;> linarith
    · rintro ⟨i,rfl⟩
      exact ⟨hi i (hr i),hroot i⟩
  exact ⟨r,hinj,hrange,by rw [hrange,Set.ncard_range_of_injective hinj],
    fun i => ⟨hr i,hdist i,hspeed i⟩⟩

assert_kernel_only Admissible.secant
assert_kernel_only Plateau.excludes
assert_kernel_only marked_roots
end TetraStereo.Engine.RingSaddle.Profile
end
