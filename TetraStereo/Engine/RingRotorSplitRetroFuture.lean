import TetraStereo.Engine.RingRotorSplitRetroGain

/-! # Exits relative to a prefix maximum revealed at the observation step -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Depth
open SplitExit
variable {Ω : Type*} [m : MeasurableSpace Ω] {ℱ : Filtration ℕ m} {μ : Measure Ω}
    {X : ℕ → Ω → ℝ} {K v r h L a δ β : ℝ} {V : Ω → ℕ}

variable {z : ℝ}

/-- Start at step n. Displacements are relative to the *old* maximum. -/
def look (X : ℕ → Ω → ℝ) (n : ℕ) (L z : ℝ) : ℕ → Ω → ℝ
  | 0, ω => -draw X n ω
  | j+1, ω => let y := look X n L z j ω
              y + live L z y * X (n+j) ω

omit [MeasurableSpace Ω] in
theorem look_first (X : ℕ → Ω → ℝ) (n j : ℕ) (L z : ℝ) (ω : Ω) :
    ∃ k ∈ Icc n (n+j), look X n L z j ω = pos X k ω - high X n ω ∧
    (∀ i, n ≤ i → i < k → pos X i ω - high X n ω ∈ Ico (z-L) z) ∧
    (k = n+j ∨ look X n L z j ω ∉ Ico (z-L) z) := by
  induction j with
  | zero => exact ⟨n,⟨le_rfl,le_rfl⟩,by rw [look,draw,neg_sub],fun i hi hh => by omega,Or.inl rfl⟩
  | succ j ih =>
    obtain ⟨k,⟨hk,hm⟩,he,hb,hl⟩ := ih
    rcases live_cases L z (look X n L z j ω) with ⟨hy,h⟩|⟨hy,h⟩
    · obtain rfl := hl.resolve_right (not_not.mpr hy)
      refine ⟨_,⟨by omega,le_rfl⟩,?_,?_,Or.inl rfl⟩
      · rw [look,h,he,Nat.add_succ,pos_step]; ring
      · intro i hi hh
        rcases lt_or_eq_of_le (show i ≤ n+j by omega) with hh'|rfl
        · exact hb i hi hh'
        · exact he ▸ hy
    · refine ⟨k,⟨hk,by omega⟩,?_,hb,Or.inr ?_⟩ <;> rw [look,h,zero_mul,add_zero] <;> assumption

omit [MeasurableSpace Ω] in
theorem look_bound {ω : Ω} (hw : ∀ i, |X i ω| ≤ K) {n : ℕ} (hs : span X n ω < L - δ)
    (hz : |z| ≤ δ) (j : ℕ) : look X n L z j ω ∈ Icc (-δ-L-K) (δ+K) := by
  have hk := (abs_nonneg _).trans (hw 0)
  obtain ⟨ha,hb⟩ := abs_le.mp hz
  induction j with
  | zero =>
    obtain ⟨hc,hd⟩ := draw_bounds X n ω
    rw [look]
    constructor <;> linarith
  | succ j ih =>
    rw [look]
    rcases live_cases L z (look X n L z j ω) with ⟨⟨hl,hu⟩,he⟩|⟨_,he⟩
    · obtain ⟨hn,hp⟩ := abs_le.mp (hw (n+j)); rw [he,one_mul]; constructor <;> linarith
    · simpa [he] using ih

omit [MeasurableSpace Ω] in
theorem survives {n : ℕ} {ω : Ω} (h : ∀ i ≤ n, pos X i ω ∈ Ico (z-L) z) :
    live L z (stopped X L z n ω) = 1 := by
  obtain ⟨k,hk,he,_⟩ := first (fun i => X i ω) L z n
  unfold stopped
  rw [he]
  exact indicator_of_mem (h k hk) _

def remainder (X : ℕ → Ω → ℝ) (L : ℝ) (N : ℕ) (ω : Ω) :=
  live (4*L) (2*L) (stopped X (4*L) (2*L) N ω)

omit [MeasurableSpace Ω] in
theorem look_late {n j : ℕ} {ω : Ω} (hs : span X n ω < L - δ) (hz : |z| ≤ δ)
    (ht : look X n L z j ω ∈ Ico (z-L) z) :
    remainder X L (n+j) ω = 1 := by
  obtain ⟨k,_,he,hb,hl⟩ := look_first X n j L z ω
  obtain rfl := hl.resolve_right (not_not.mpr ht)
  have ho := inside (X := X) ω (Nat.zero_le n)
  rw [pos_zero] at ho
  obtain ⟨hm,hM⟩ := ho
  obtain ⟨ha,hc⟩ := abs_le.mp hz
  have hd := (abs_nonneg _).trans hz
  unfold span at hs
  apply survives
  intro i hi
  rcases le_total i n with h|h
  · obtain ⟨hb',ht'⟩ := inside (X := X) ω h
    constructor <;> linarith
  have hh : pos X i ω - high X n ω ∈ Ico (z-L) z := by
    rcases lt_or_eq_of_le hi with g|g
    · exact hb i h g
    · rw [g,← he]; exact ht
  obtain ⟨h₁,h₂⟩ := hh
  constructor <;> linarith

omit [MeasurableSpace Ω] in
theorem look_upper {n j : ℕ} {ω : Ω} (hs : span X n ω < L - δ)
    (hu : δ ≤ look X n L δ j ω) :
    high X n ω + δ ≤ stopped X L (high X n ω + δ) (n+j) ω := by
  obtain ⟨k,⟨_,hk⟩,he,hb,_⟩ := look_first X n j L δ ω
  obtain ⟨i,hi,hg,hp,hl⟩ := first (fun i => X i ω) L (high X n ω+δ) (n+j)
  unfold stopped
  rw [hg]
  change high X n ω + δ ≤ pos X i ω
  by_contra! hh
  have hki : i < k := by
    rcases lt_trichotomy i k with h|rfl|h
    · exact h
    · linarith
    · have h' : pos X k ω < high X n ω + δ := (hp k h).2
      linarith
  have hyp := hl.resolve_left (by omega)
  apply hyp
  refine ⟨?_,hh⟩
  change high X n ω + δ - L ≤ pos X i ω
  rcases le_total i n with h|h
  · unfold span at hs
    linarith only [hs,(inside (X := X) ω h).1]
  · linarith only [(hb i h hki).1]

assert_kernel_only look_upper
assert_kernel_only look_late

end TetraStereo.Engine.RingSaddle.Depth
