import TetraStereo.Combinatorics.UniversalMolResonanceRead

/-!
# Exactly which panels of observables separate all real two-term combinations?

An individual reading may fit a classical mixture and still require a weight
inconsistent with the other readings. The criterion below compares the two
vectors of endpoint differences and overlap-corrected matrix elements.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance

variable {s x y : ℝ} {ι : Type*}

theorem read_eq_mix_iff (hs : |s| < 1) (q : Probe ℝ) (h : x ≠ 0 ∨ y ≠ 0) (p : ℝ) :
    read s q x y = mix q p ↔
      2*x*y*q.residual s = (p*mass s x y - x^2)*q.delta := by
  rw [read, div_eq_iff (mass_pos hs h).ne', mix, Probe.residual, Probe.delta, mass]
  constructor <;> intro he <;> linarith only [he]

/-- Both coefficients are required to be nonzero. If the residual vector
is proportional to the endpoint difference, a common mixture exists
for at least one such direction, even when the proportionality factor
falls outside the unit interval. -/
theorem some_match_iff (hs : |s| < 1) (Q : ι → Probe ℝ) :
    (∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ Matches s Q x y) ↔
      ∃ t : ℝ, ∀ i, (Q i).residual s = t * (Q i).delta := by
  constructor
  · rintro ⟨x,y,hx,hy,p,_,_,hp⟩
    have nz : 2*x*y ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hx) hy
    refine ⟨(p*mass s x y-x^2)/(2*x*y), fun i => ?_⟩
    rw [div_mul_eq_mul_div, eq_div_iff nz, mul_comm]
    exact (read_eq_mix_iff hs _ (Or.inl hx) p).mp (hp i)
  rintro ⟨t,ht⟩
  by_cases z : t = 0
  · subst t
    by_cases sz : s = 0
    · subst s
      refine ⟨1,1,one_ne_zero,one_ne_zero,1/2,by norm_num,by norm_num,fun i => ?_⟩
      rw [read_eq_mix_iff hs _ (Or.inl one_ne_zero) _, ht i, mass]
      ring
    refine ⟨1,-2*s,one_ne_zero,mul_ne_zero (by norm_num) sz,
      1,zero_le_one,le_rfl,fun i => ?_⟩
    rw [read_eq_mix_iff hs _ (Or.inl one_ne_zero) _, ht i, mass]
    ring
  refine ⟨-2*t,1,mul_ne_zero (by norm_num) z,one_ne_zero,0,le_rfl,zero_le_one,fun i => ?_⟩
  rw [read_eq_mix_iff hs _ (Or.inr one_ne_zero) _, ht i]
  ring

/-- A pivot or the zero residual vector covers even a constant panel. -/
theorem pivot_iff (s : ℝ) (Q : ι → Probe ℝ) :
    (∃ t : ℝ, ∀ i, (Q i).residual s = t * (Q i).delta) ↔
      (∀ i, (Q i).residual s = 0) ∨
      (∃ i, (Q i).delta ≠ 0 ∧
        ∀ j, (Q j).residual s * (Q i).delta = (Q i).residual s * (Q j).delta) := by
  constructor
  · rintro ⟨t,ht⟩
    by_cases h : ∃ i, (Q i).delta ≠ 0
    · obtain ⟨i,hi⟩ := h
      refine Or.inr ⟨i,hi,fun j => ?_⟩
      rw [ht j,ht i]
      ring
    push Not at h
    exact Or.inl fun i => by rw [ht i,h i,mul_zero]
  rintro (zero | ⟨i,hi,h⟩)
  · exact ⟨0,fun j => by rw [zero j,zero_mul]⟩
  refine ⟨(Q i).residual s / (Q i).delta, fun j => ?_⟩
  rw [div_mul_eq_mul_div, eq_div_iff hi]
  exact h j

/-- A single nonzero minor suffices to rule out every common mixture. -/
theorem pair_separates (hs : |s| < 1) (Q : ι → Probe ℝ) (i j : ι)
    (hne : (Q j).residual s * (Q i).delta ≠ (Q i).residual s * (Q j).delta)
    (hx : x ≠ 0) (hy : y ≠ 0) : ¬ Matches s Q x y := by
  intro h
  obtain ⟨t,ht⟩ := (some_match_iff hs Q).mp ⟨x,y,hx,hy,h⟩
  apply hne
  rw [ht j,ht i]
  ring

noncomputable def Probe.real (q : Probe ℚ) : Probe ℝ := ⟨q.a,q.b,q.d⟩

variable {n : ℕ}

/-- The flags mean that every direction has some matching classical
mixture and that at least one genuine two-term direction has one.
Invalid overlaps are rejected separately. -/
def classify (s : ℚ) (Q : Fin n → Probe ℚ) : Option (Bool × Bool) :=
  if |s| < 1 then
    some (decide (∀ i, (Q i).b = s*(Q i).a ∧ (Q i).b = s*(Q i).d),
      decide ((∀ i, (Q i).residual s = 0) ∨
        (∃ i, (Q i).delta ≠ 0 ∧
          ∀ j, (Q j).residual s * (Q i).delta = (Q i).residual s * (Q j).delta)))
  else none

theorem classify_none (s : ℚ) (Q : Fin n → Probe ℚ) :
    classify s Q = none ↔ 1 ≤ |(s : ℝ)| := by
  simp [classify]
  norm_cast

theorem classify_correct (s : ℚ) (Q : Fin n → Probe ℚ) {a b : Bool}
    (h : classify s Q = some (a,b)) :
    |(s : ℝ)| < 1 ∧
    (a = true ↔ ∀ x y, x ≠ 0 ∨ y ≠ 0 → Matches s (fun i => (Q i).real) x y) ∧
    (b = true ↔ ∃ x y, x ≠ 0 ∧ y ≠ 0 ∧ Matches s (fun i => (Q i).real) x y) := by
  unfold classify at h
  split at h
  · rename_i hs
    have hr : |(s : ℝ)| < 1 := by exact_mod_cast hs
    cases h
    refine ⟨hr,?_,?_⟩
    · rw [decide_eq_true_eq, all_match_iff hr]
      dsimp only [Probe.real]
      norm_cast
    rw [decide_eq_true_eq, some_match_iff hr, pivot_iff]
    dsimp only [Probe.real, Probe.residual, Probe.delta]
    norm_cast
  contradiction

#guard classify 1 (fun _ : Fin 1 => ⟨1,1,1⟩) == none
#guard classify (1/2) (fun _ : Fin 1 => ⟨1,1/2,1⟩) == some (true,true)
#guard classify (1/2) (fun _ : Fin 1 => ⟨1,0,1⟩) == some (false,false)
#guard classify (1/2) (fun _ : Fin 1 => ⟨1,0,0⟩) == some (false,true)

assert_kernel_only read_eq_mix_iff
assert_kernel_only some_match_iff
assert_kernel_only pivot_iff
assert_kernel_only pair_separates
assert_kernel_only classify_none
assert_kernel_only classify_correct

end TetraStereo.Combinatorics.UniversalStereo.Resonance
