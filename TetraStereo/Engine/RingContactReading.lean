import TetraStereo.Engine.RingContactOrder

/-!
# Population bounds after observing a single contact

Invert a closed band of calibrated signals. A contradictory constant constraint
or a reversed band makes the interval empty, indicated by a lower bound above
its upper bound. Strict preference requires a nonempty smaller answer set.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactReading
open RingContactRange RingContactOrder
noncomputable section

/-- Bounds contributed by the half-line p*d ≤ z on [0,1].
The sentinel 2 excludes the entire unit interval. -/
def cutLo (d z : ℝ) : ℝ :=
  if d < 0 then z/d else if d = 0 ∧ z < 0 then 2 else 0

def cutHi (d z : ℝ) : ℝ := if 0 < d then z/d else 1

theorem line_iff {p : ℝ} (hp : unit p) (d z : ℝ) :
    p*d ≤ z ↔ cutLo d z ≤ p ∧ p ≤ cutHi d z := by
  rcases lt_trichotomy d 0 with h|h|h
  · simp only [cutLo,cutHi,if_pos h,if_neg (not_lt.mpr h.le),
      div_le_iff_of_neg h,and_iff_left hp.2]
  · subst d
    rcases lt_or_ge z 0 with hz|hz
    · have hn : ¬(2:ℝ) ≤ p := by linarith only [hp.2]
      simp [cutLo,cutHi,hz,not_le.mpr hz,hn]
    · simp [cutLo,cutHi,not_lt.mpr hz,hz,hp.1,hp.2]
  · simp [cutLo,cutHi,h,not_lt.mpr h.le,h.ne',hp.1,le_div_iff₀ h]

def low (r : Profile) (a b : ℝ) : ℝ :=
  if a ≤ b then max 0 (max (cutLo (r.l1-r.l0) (b-r.l0)) (cutLo (r.u0-r.u1) (r.u0-a)))
  else 2

def high (r : Profile) (a b : ℝ) : ℝ :=
  min 1 (min (cutHi (r.l1-r.l0) (b-r.l0)) (cutHi (r.u0-r.u1) (r.u0-a)))

variable {X : Type*} {J : X → Bool} {F H : X → ℝ} {r s : Profile}

/-- The endpoints are sharp for all bands, including empty and singleton bands,
and for either direction of change of each conditional signal bound. -/
theorem fits_iff (hf : Exact J F r) (p a b : ℝ) :
    fits J F p a b ↔ low r a b ≤ p ∧ p ≤ high r a b := by
  unfold low high
  by_cases hab : a ≤ b
  · rw [if_pos hab, band_iff hf p a b hab]
    simp only [max_le_iff,le_min_iff]
    unfold Profile.lo Profile.hi seg
    constructor
    · rintro ⟨hp,h₁,h₂⟩
      have x := (line_iff hp (r.l1-r.l0) (b-r.l0)).mp (by linarith only [h₁])
      have y := (line_iff hp (r.u0-r.u1) (r.u0-a)).mp (by linarith only [h₂])
      exact ⟨⟨hp.1,x.1,y.1⟩,hp.2,x.2,y.2⟩
    · rintro ⟨⟨h₀,l₁,l₂⟩,h₁,u₁,u₂⟩
      have hp : unit p := ⟨h₀,h₁⟩
      have x := (line_iff hp _ _).mpr ⟨l₁,u₁⟩
      have y := (line_iff hp _ _).mpr ⟨l₂,u₂⟩
      exact ⟨hp,by linarith only [x],by linarith only [y]⟩
  · rw [if_neg hab]
    constructor
    · rintro ⟨_,_,l,u⟩
      exact (hab (l.trans u)).elim
    · rintro ⟨l,u⟩
      exfalso
      linarith only [l,(le_min_iff.mp u).1]

theorem feasible_iff (hf : Exact J F r) (a b : ℝ) :
    (∃ p, fits J F p a b) ↔ low r a b ≤ high r a b := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨l,u⟩ := (fits_iff hf p a b).mp hp
    exact l.trans u
  · intro h
    exact ⟨_,(fits_iff hf _ a b).mpr ⟨le_rfl,h⟩⟩

/-- A nonempty strict subset of compatible populations. No joint likelihood,
prior or particular generating sample is assumed. -/
def Tighter (J : X → Bool) (F H : X → ℝ) (a b c d : ℝ) : Prop :=
  (∃ p, fits J F p a b) ∧
  (∀ p, fits J F p a b → fits J H p c d) ∧
  ∃ p, fits J H p c d ∧ ¬ fits J F p a b

theorem tighter_iff (hf : Exact J F r) (hh : Exact J H s) (a b c d : ℝ) :
    Tighter J F H a b c d ↔
      low r a b ≤ high r a b ∧
      low s c d ≤ low r a b ∧ high r a b ≤ high s c d ∧
      (low s c d < low r a b ∨ high r a b < high s c d) := by
  unfold Tighter
  rw [feasible_iff hf]
  simp only [fits_iff hf,fits_iff hh]
  constructor
  · rintro ⟨ok,sub,p,⟨l,u⟩,miss⟩
    refine ⟨ok,(sub _ ⟨le_rfl,ok⟩).1,(sub _ ⟨ok,le_rfl⟩).2,?_⟩
    by_cases lt : p < low r a b
    · exact Or.inl (l.trans_lt lt)
    · exact Or.inr (lt_of_lt_of_le (lt_of_not_ge fun h => miss ⟨le_of_not_gt lt,h⟩) u)
  · rintro ⟨ok,l,u,strict⟩
    refine ⟨ok,fun _ h => ⟨l.trans h.1,h.2.trans u⟩,?_⟩
    have full := l.trans (ok.trans u)
    rcases strict with lt|lt
    · exact ⟨_,⟨le_rfl,full⟩,fun h => (not_le.mpr lt) h.1⟩
    · exact ⟨_,⟨full,le_rfl⟩,fun h => (not_le.mpr lt) h.2⟩

assert_kernel_only line_iff
assert_kernel_only fits_iff
assert_kernel_only feasible_iff
assert_kernel_only tighter_iff
end
end TetraStereo.Engine.RingContactReading
