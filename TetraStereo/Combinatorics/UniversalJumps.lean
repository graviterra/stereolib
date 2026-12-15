import TetraStereo.Combinatorics.UniversalOverlap

/-!
# From independent signed steps to exact bridge error budgets

A step with nominal magnitude a may take either sign, with an additive
error in [−e,e]. If a is at least e this is exactly choosing a positive
or zero perturbed magnitude, then orienting it. A matched pair of E
shoulders can realize the chosen step by taking equal perturbations.
-/
namespace TetraStereo.Combinatorics.Universal.Overlap

def Reach (e : ℝ) : List ℝ → ℝ → Prop
  | [], x => x = 0
  | a::as, x => ∃ y, Reach e as y ∧ (|x-y-a| ≤ e ∨ |x-y+a| ≤ e)

noncomputable def totals : List ℝ → List ℝ
  | [] => [0]
  | a::as => (totals as).flatMap fun b => [b+a,b-a]

theorem split_error (x b a r e : ℝ) (hr : 0 ≤ r) (he : 0 ≤ e) :
    (∃ y, |y-b| ≤ r ∧ |x-y-a| ≤ e) ↔ |x-(b+a)| ≤ r+e := by
  simp only [abs_le]
  constructor
  · rintro ⟨y,u,v⟩; constructor <;> linarith
  · intro h
    refine ⟨max (b-r) (x-a-e),?_⟩
    simp only [max_def]
    split <;> constructor <;> constructor <;> linarith

theorem reach_iff (e : ℝ) (he : 0 ≤ e) (as : List ℝ) (x : ℝ) :
    Reach e as x ↔ ∃ b ∈ totals as, |x-b| ≤ as.length*e := by
  induction as generalizing x with
  | nil => simp [Reach,totals]
  | cons a as ih =>
    simp only [Reach,ih,totals,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,
      List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    have h (b a : ℝ) := split_error x b a (as.length*e) e (by positivity) he
    constructor
    · rintro ⟨y,⟨b,hb,hy⟩,hx|hx⟩
      · exact ⟨b+a,⟨b,hb,Or.inl rfl⟩,(h b a).mp ⟨y,hy,hx⟩⟩
      · refine ⟨b-a,⟨b,hb,Or.inr rfl⟩,?_⟩
        rw [sub_eq_add_neg b]
        exact (h b (-a)).mp ⟨y,hy,by simpa using hx⟩
    · rintro ⟨_,⟨b,hb,rfl|rfl⟩,hx⟩
      · obtain ⟨y,hy,hu⟩ := (h b a).mpr hx
        exact ⟨y,⟨b,hb,hy⟩,Or.inl hu⟩
      · rw [sub_eq_add_neg b] at hx
        obtain ⟨y,hy,hu⟩ := (h b (-a)).mpr hx
        exact ⟨y,⟨b,hb,hy⟩,Or.inr (by simpa using hu)⟩

theorem mirror (as : List ℝ) (b : ℝ) (h : b ∈ totals as) : -b ∈ totals as := by
  induction as generalizing b with
  | nil => simp [totals] at h; simp [totals,h]
  | cons a as ih =>
    simp only [totals,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
    obtain ⟨c,hc,rfl|rfl⟩ := h
    · exact ⟨-c,ih _ hc,Or.inr (by ring)⟩
    · exact ⟨-c,ih _ hc,Or.inl (by ring)⟩

theorem absolute_iff (e : ℝ) (he : 0 ≤ e) (as : List ℝ) (x : ℝ) (hx : 0 ≤ x) :
    Reach e as x ↔ ∃ b ∈ (totals as).map abs, |x-b| ≤ as.length*e := by
  rw [reach_iff e he]
  constructor
  · rintro ⟨b,hb,h⟩
    refine ⟨|b|,List.mem_map.mpr ⟨b,hb,rfl⟩,?_⟩
    simpa only [abs_of_nonneg hx] using (abs_abs_sub_abs_le_abs_sub x b).trans h
  · rintro ⟨_,hb,h⟩
    obtain ⟨b,hmem,rfl⟩ := List.mem_map.mp hb
    refine ⟨|b|,?_,h⟩
    rcases le_total 0 b with u|u
    · rwa [abs_of_nonneg u]
    rw [abs_of_nonpos u]; exact mirror _ _ hmem

assert_kernel_only reach_iff
assert_kernel_only absolute_iff
end TetraStereo.Combinatorics.Universal.Overlap
