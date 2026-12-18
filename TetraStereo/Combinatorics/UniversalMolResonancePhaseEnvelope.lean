import TetraStereo.Combinatorics.UniversalMolResonanceSingletWitness

/-!
# Ground spin sectors in a uniform field

For each total spin S the zero-field minimum e(S) is attained at
magnetizations ±S. Minimization over M therefore gives e(S) − |B|S.
All four lines compete directly. Intersections of nonadjacent lines
matter if a sector is skipped. Equalities retain every ground sector.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase

/-- The spin sectors on the lower envelope, including all ties. -/
def Wins (e : Fin 4 → ℝ) (B : ℝ) (s : Fin 4) : Prop :=
  ∀ t : Fin 4, e s - |B| * (s.val : ℝ) ≤ e t - |B| * (t.val : ℝ)

private theorem four (P : Fin 4 → Prop) : (∀ s, P s) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h 0,h 1,h 2,h 3⟩,?_⟩
  rintro ⟨a,b,c,d⟩ s
  fin_cases s <;> assumption

theorem wins_zero (e : Fin 4 → ℝ) (B : ℝ) :
    Wins e B 0 ↔ |B| ≤ e 1 - e 0 ∧ |B| ≤ (e 2 - e 0)/2 ∧ |B| ≤ (e 3 - e 0)/3 := by
  rw [Wins, four]
  norm_num
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem wins_one (e : Fin 4 → ℝ) (B : ℝ) :
    Wins e B 1 ↔ e 1 - e 0 ≤ |B| ∧ |B| ≤ e 2 - e 1 ∧ |B| ≤ (e 3 - e 1)/2 := by
  rw [Wins, four]
  norm_num
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem wins_two (e : Fin 4 → ℝ) (B : ℝ) :
    Wins e B 2 ↔ (e 2 - e 0)/2 ≤ |B| ∧ e 2 - e 1 ≤ |B| ∧ |B| ≤ e 3 - e 2 := by
  rw [Wins, four]
  norm_num
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem wins_three (e : Fin 4 → ℝ) (B : ℝ) :
    Wins e B 3 ↔ (e 3 - e 0)/3 ≤ |B| ∧ (e 3 - e 1)/2 ≤ |B| ∧ e 3 - e 2 ≤ |B| := by
  rw [Wins, four]
  norm_num
  constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

theorem exists_winner (e : Fin 4 → ℝ) (B : ℝ) : ∃ s, Wins e B s := by
  obtain ⟨s,_,least⟩ := Finset.univ.exists_min_image
    (fun s : Fin 4 => e s - |B| * (s.val : ℝ)) Finset.univ_nonempty
  exact ⟨s, fun t => least t (Finset.mem_univ _)⟩

theorem wins_neg (e : Fin 4 → ℝ) (B : ℝ) (s : Fin 4) : Wins e (-B) s ↔ Wins e B s := by
  simp only [Wins, abs_neg]

theorem wins_zero_field (e : Fin 4 → ℝ) (s : Fin 4) :
    Wins e 0 s ↔ ∀ t, e s ≤ e t := by
  simp [Wins]

/-- Any winner at a larger field magnitude has at least as much spin as
every winner at a smaller one, including ties at either endpoint. -/
theorem ordered {e : Fin 4 → ℝ} {B C : ℝ} {s t : Fin 4} (h : |B| < |C|)
    (hs : Wins e B s) (ht : Wins e C t) : s ≤ t := by
  by_contra! hst
  have d : (t.val : ℝ) < (s.val : ℝ) := Nat.cast_lt.mpr hst
  have pos := mul_pos (sub_pos.mpr h) (sub_pos.mpr d)
  linarith only [pos, hs t, ht s]

/-- An intersection is a transition only if one of the lines is lowest. -/
theorem tie_iff {e : Fin 4 → ℝ} {B : ℝ} {s t : Fin 4} (hs : Wins e B s) (st : s < t) :
    Wins e B t ↔ |B| = (e t - e s) / ((t.val : ℝ) - (s.val : ℝ)) := by
  have d : (s.val : ℝ) < (t.val : ℝ) := Nat.cast_lt.mpr st
  rw [eq_div_iff (sub_pos.mpr d).ne']
  constructor
  · exact fun ht => by linarith only [hs t, ht s]
  · exact fun h r => by linarith only [h,hs r]

/-- Exact tests for an intermediate spin to appear even at a single field. -/
theorem occurs_one (e : Fin 4 → ℝ) :
    (∃ B, Wins e B 1) ↔ max 0 (e 1 - e 0) ≤ min (e 2 - e 1) ((e 3 - e 1)/2) := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨a,b,c⟩ := (wins_one e B).mp h
    exact (max_le (abs_nonneg B) a).trans (le_min b c)
  · intro h
    refine ⟨max 0 (e 1 - e 0),?_⟩
    rw [wins_one, abs_of_nonneg (le_max_left _ _)]
    exact ⟨le_max_right _ _, h.trans (min_le_left _ _), h.trans (min_le_right _ _)⟩

theorem occurs_two (e : Fin 4 → ℝ) :
    (∃ B, Wins e B 2) ↔ max 0 (max ((e 2 - e 0)/2) (e 2 - e 1)) ≤ e 3 - e 2 := by
  constructor
  · rintro ⟨B,h⟩
    obtain ⟨a,b,c⟩ := (wins_two e B).mp h
    exact (max_le (abs_nonneg B) (max_le a b)).trans c
  · intro h
    refine ⟨e 3 - e 2,?_⟩
    have m := (le_max_right _ _).trans h
    rw [wins_two, abs_of_nonneg ((le_max_left _ _).trans h)]
    exact ⟨(le_max_left _ _).trans m, (le_max_right _ _).trans m, le_rfl⟩

/-- The only input required of a zero-field spectrum with levels (S,M,E). -/
structure SectorBounds (level : Fin 4 → ℝ → ℝ → Prop) (e : Fin 4 → ℝ) : Prop where
  lower : ∀ s m E, level s m E → e s ≤ E
  range : ∀ s m E, level s m E → -(s.val : ℝ) ≤ m ∧ m ≤ (s.val : ℝ)
  top : ∀ s, level s (s.val : ℝ) (e s)
  bottom : ∀ s, level s (-(s.val : ℝ)) (e s)

/-- A zero-field level whose Zeeman-shifted energy is globally minimal. -/
def Ground (level : Fin 4 → ℝ → ℝ → Prop) (B : ℝ) (s : Fin 4) (m E : ℝ) : Prop :=
  level s m E ∧ ∀ t n F, level t n F → E - B*m ≤ F - B*n

variable {level : Fin 4 → ℝ → ℝ → Prop} {e : Fin 4 → ℝ}

theorem SectorBounds.zeeman (h : SectorBounds level e) (B : ℝ) {s : Fin 4} {m E : ℝ}
    (l : level s m E) : B*m ≤ |B| * (s.val : ℝ) := by
  obtain ⟨lo,hi⟩ := h.range s m E l
  rcases le_total 0 B with pos | neg
  · rw [abs_of_nonneg pos]
    exact mul_le_mul_of_nonneg_left hi pos
  · rw [abs_of_nonpos neg,neg_mul,← mul_neg]
    exact mul_le_mul_of_nonpos_left lo neg

theorem SectorBounds.attained (h : SectorBounds level e) (B : ℝ) (s : Fin 4) :
    ∃ m, level s m (e s) ∧ B*m = |B| * (s.val : ℝ) := by
  rcases le_total 0 B with pos | neg
  · exact ⟨_,h.top s,by rw [abs_of_nonneg pos]⟩
  · exact ⟨_,h.bottom s,by rw [abs_of_nonpos neg,neg_mul,mul_neg]⟩

theorem alignment (s : Fin 4) (B m : ℝ) :
    B*m = |B| * (s.val : ℝ) ↔ B = 0 ∨ (0 < B ∧ m = (s.val : ℝ)) ∨
      (B < 0 ∧ m = -(s.val : ℝ)) := by
  rcases lt_trichotomy 0 B with pos | zero | neg
  · rw [abs_of_pos pos]
    simp [pos.ne',pos,not_lt_of_ge pos.le,mul_right_inj' pos.ne']
  · simp [← zero]
  · rw [abs_of_neg neg, neg_mul, ← mul_neg,mul_right_inj' neg.ne]
    simp [neg.ne,neg,not_lt_of_ge neg.le]

/-- Every joint ground level simultaneously minimizes the zero-field
energy in its spin sector and the Zeeman term within that sector. -/
theorem ground_iff (h : SectorBounds level e) (B : ℝ) (s : Fin 4) (m E : ℝ) :
    Ground level B s m E ↔ level s m E ∧ Wins e B s ∧ E = e s ∧ B*m = |B| * (s.val : ℝ) := by
  constructor
  · rintro ⟨l,low⟩
    have a := h.lower s m E l
    have b := h.zeeman B l
    have all (t : Fin 4) : E - B*m ≤ e t - |B| * (t.val : ℝ) := by
      obtain ⟨n,hn,eq⟩ := h.attained B t
      rw [← eq]
      exact low _ _ _ hn
    exact ⟨l,fun t => (sub_le_sub a b).trans (all t),
      by linarith only [a,b,all s],by linarith only [a,b,all s]⟩
  · rintro ⟨l,w,rfl,b⟩
    refine ⟨l, ?_⟩
    intro t n F f
    rw [b]
    exact (w t).trans (sub_le_sub (h.lower t n F f) (h.zeeman B f))

theorem sector_iff (h : SectorBounds level e) (B : ℝ) (s : Fin 4) :
    (∃ m E, Ground level B s m E) ↔ Wins e B s := by
  constructor
  · rintro ⟨m,E,g⟩
    exact ((ground_iff h B s m E).mp g).2.1
  · intro w
    obtain ⟨m,l,a⟩ := h.attained B s
    exact ⟨m,e s,(ground_iff h B s m (e s)).mpr ⟨l,w,rfl,a⟩⟩

theorem exists_ground (h : SectorBounds level e) (B : ℝ) :
    ∃ s m E, Ground level B s m E := by
  obtain ⟨s,w⟩ := exists_winner e B
  exact ⟨s,(sector_iff h B s).mpr w⟩

assert_kernel_only wins_zero
assert_kernel_only wins_one
assert_kernel_only wins_two
assert_kernel_only wins_three
assert_kernel_only exists_winner
assert_kernel_only wins_neg
assert_kernel_only wins_zero_field
assert_kernel_only ordered
assert_kernel_only tie_iff
assert_kernel_only occurs_one
assert_kernel_only occurs_two
assert_kernel_only SectorBounds.zeeman
assert_kernel_only SectorBounds.attained
assert_kernel_only alignment
assert_kernel_only ground_iff
assert_kernel_only sector_iff
assert_kernel_only exists_ground

end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase
