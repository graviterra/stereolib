import TetraStereo.Combinatorics.HexagonCageAxis

/-!
# Closed segment tests with no tolerance

For two unit edges, test the two endpoints of the second segment and
the unique possible interior solution of the two projection equations.
When the Gram determinant vanishes, the segments are parallel and have
equal length, so at least one endpoint test detects an intersection.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip
open scoped InnerProductSpace

def meets (u v w : V) : Prop :=
  ∃ s t : ℝ, s ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 ∧ s • u = w + t • v

def sample (u v w : P) (t : ℚ) : Bool :=
  let s := dot u w + dot u v * t
  decide (0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ s • u = w + t • v)

def parameter (u v w : P) : ℚ := (dot u v * dot u w - dot v w)/(1-dot u v ^ 2)

def hit (u v w : P) : Bool :=
  sample u v w 0 || sample u v w 1 || sample u v w (parameter u v w)

private theorem sample_iff (f : Axes) (u v w : P) (t : ℚ) :
    sample u v w t = true ↔
      let s := ⟪f.act u,f.act w⟫_ℝ + ⟪f.act u,f.act v⟫_ℝ * t
      s ∈ Set.Icc (0:ℝ) 1 ∧ (t:ℝ) ∈ Set.Icc (0:ℝ) 1 ∧
        s • f.act u = f.act w + (t:ℝ) • f.act v := by
  unfold sample
  simp only [decide_eq_true_eq, Set.mem_Icc, f.act_dot]
  rw [← f.act_smul,← f.act_add]
  have hs : ((dot u w + dot u v * t : ℚ) : ℝ) =
      (dot u w : ℝ) + (dot u v : ℝ) * t := by push_cast; rfl
  rw [← hs, ← f.act_smul, f.injective.eq_iff]
  norm_cast
  tauto

private theorem projected {u v w : V} {s t : ℝ} (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1)
    (eq : s • u = w + t • v) :
    s = ⟪u,w⟫_ℝ + ⟪u,v⟫_ℝ*t ∧ s*⟪u,v⟫_ℝ = ⟪v,w⟫_ℝ + t := by
  have h := congrArg (fun x => ⟪u,x⟫_ℝ) eq
  have k := congrArg (fun x => ⟪v,x⟫_ℝ) eq
  simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hu,hv,real_inner_comm u v] at h k
  constructor <;> linarith

private theorem parallel {u v w : V} {s t : ℝ} (hu : ‖u‖^2 = 1) (hv : ‖v‖^2 = 1)
    (eq : s • u = w + t • v) (he : 1 - ⟪u,v⟫_ℝ^2 = 0)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (⟪u,w⟫_ℝ ∈ Set.Icc (0:ℝ) 1 ∧ ⟪u,w⟫_ℝ • u = w) ∨
    (⟪u,w⟫_ℝ + ⟪u,v⟫_ℝ ∈ Set.Icc (0:ℝ) 1 ∧ (⟪u,w⟫_ℝ + ⟪u,v⟫_ℝ) • u = w+v) := by
  have h := (projected hu hv eq).1
  have ev : v = ⟪u,v⟫_ℝ • u := by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    apply sq_eq_zero_iff.mp
    rw [norm_sub_sq_real, norm_smul, mul_pow, Real.norm_eq_abs,sq_abs,hu,hv,
      real_inner_smul_right, real_inner_comm u v]
    nlinarith
  have ew : ⟪u,w⟫_ℝ • u = w := by
    rw [ev] at eq
    have k := eq
    rw [h, add_smul,mul_comm, mul_smul] at k
    exact add_right_cancel k
  by_cases hw : ⟪u,w⟫_ℝ ∈ Set.Icc (0:ℝ) 1
  · exact Or.inl ⟨hw,ew⟩
  right
  refine ⟨?_,by rw [add_smul,ew,← ev]⟩
  have h' : ⟪u,v⟫_ℝ = 1 ∨ ⟪u,v⟫_ℝ = -1 := by
    apply eq_or_eq_neg_of_sq_eq_sq
    linarith
  simp only [Set.mem_Icc] at hs ht hw ⊢
  rw [not_and_or] at hw
  rcases hw with ha|ha <;> rcases h' with hb|hb <;> rw [hb] at h ⊢ <;>
    constructor <;> linarith

theorem hit_iff (f : Axes) (u v w : P)
    (hu : ‖f.act u‖^2 = 1) (hv : ‖f.act v‖^2 = 1) :
    hit u v w = true ↔ meets (f.act u) (f.act v) (f.act w) := by
  simp only [hit,Bool.or_eq_true,sample_iff f]
  constructor
  · rintro ((h|h)|h) <;> exact ⟨_,_,h⟩
  rintro ⟨s,t,hs,ht,eq⟩
  by_cases he : 1 - ⟪f.act u,f.act v⟫_ℝ^2 = 0
  · left
    simpa using (parallel hu hv eq he hs ht)
  right
  obtain ⟨h,k⟩ := projected hu hv eq
  have ep : (parameter u v w : ℝ) = t := by
    unfold parameter
    push_cast
    simp only [← f.act_dot]
    apply (div_eq_iff he).mpr
    rw [h] at k
    linarith
  rw [ep, ← h]
  exact ⟨hs,ht,eq⟩

assert_kernel_only hit_iff

end TetraStereo.Combinatorics.HexagonCage
