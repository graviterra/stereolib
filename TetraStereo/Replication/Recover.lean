import TetraStereo.Replication.Realize

/-!
# The classification and intrinsic reconstruction from observations

Seen records the lower interval under the observed maximum, including the
empty-family convention. It works for any set of tests, finite or infinite.
-/

namespace Replication
open Finset
universe u v

variable {X : Type u} {W : Type v} {s : W → X → ℝ}

/-- All observable lower thresholds. If the family is empty the interval
is empty. Otherwise its right endpoint is the maximum. -/
def Seen (s : W → X → ℝ) (A : Finset X) (t : W) (v : ℝ) : Prop :=
  ∃ a ∈ A, v ≤ s t a

/-- A strict winner against all other members of a reference family. -/
def Winner (s : W → X → ℝ) (A : Finset X) (x : X) : Prop :=
  x ∈ A ∧ ∃ t, ∀ a ∈ A, a ≠ x → s t a < s t x

variable [Fintype X]

noncomputable def pool (s : W → X → ℝ) (A : Finset X) : Finset X := by
  classical
  exact univ.filter (Hidden s A)

lemma mem_pool {A : Finset X} {x : X} : x ∈ pool s A ↔ Hidden s A x := by
  classical
  simp [pool]

noncomputable def hull (s : W → X → ℝ) : ClosureOperator (Finset X) :=
  ClosureOperator.mk' (pool s)
    (by
      intro A B sub x hx
      apply mem_pool.mpr
      intro t
      obtain ⟨a, ha, le⟩ := mem_pool.mp hx t
      exact ⟨a, sub ha, le⟩)
    (fun _ x hx => mem_pool.mpr fun _ => ⟨x, hx, le_rfl⟩)
    (by
      intro A x hx
      apply mem_pool.mpr
      intro t
      obtain ⟨y, hy, xy⟩ := mem_pool.mp hx t
      obtain ⟨a, ha, ya⟩ := mem_pool.mp hy t
      exact ⟨a, ha, xy.trans ya⟩)

lemma realizes_hull (s : W → X → ℝ) : Realizes s (hull s) :=
  fun _ _ => mem_pool

lemma hull_empty (exp : Experiment s) : hull s ∅ = ∅ := by
  obtain ⟨t⟩ := exp.available
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨a, ha, _⟩ := (realizes_hull s _ _).mp hx t
  exact notMem_empty _ ha

lemma seen_extend (s : W → X → ℝ) (A : Finset X) : Seen s (hull s A) = Seen s A := by
  funext t v
  apply propext
  constructor
  · rintro ⟨x, hx, h⟩
    obtain ⟨a, ha, le⟩ := (realizes_hull s _ _).mp hx t
    exact ⟨a, ha, h.trans le⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨a, (hull s).le_closure A ha, h⟩

theorem seen_iff_hull (A B : Finset X) :
    Seen s A = Seen s B ↔ hull s A = hull s B := by
  constructor
  · intro h
    apply Finset.ext
    intro x
    rw [realizes_hull, realizes_hull]
    change (∀ t, Seen s A t (s t x)) ↔ ∀ t, Seen s B t (s t x)
    rw [h]
  · intro h
    exact (seen_extend s A).symm.trans (by rw [h, seen_extend])

variable [DecidableEq X]

theorem winner_iff_extreme (exp : Experiment s) (A : Finset X) (x : X) :
    Winner s A x ↔ x ∈ extreme (hull s) (hull s A) := by
  have req : extreme (hull s) (hull s A) ⊆ A := extreme_required rfl
  have ae := composition_antiExchange exp (realizes_hull s)
  constructor
  · rintro ⟨hx, t, win⟩
    by_contra hn
    have sub : extreme (hull s) (hull s A) ⊆ A.erase x := by
      intro z hz
      exact mem_erase.mpr ⟨fun e => hn (e ▸ hz), req hz⟩
    have m := (hull s).monotone (show _ ≤ A.erase x from sub)
    rw [extreme_generates ae ((hull s).idempotent A)] at m
    have hh : x ∈ hull s (A.erase x) := m ((hull s).le_closure A hx)
    obtain ⟨a, ha, hle⟩ := (realizes_hull s _ _).mp hh t
    obtain ⟨ne, ha'⟩ := mem_erase.mp ha
    exact (win a ha' ne).not_ge hle
  · intro he
    refine ⟨req he, ?_⟩
    have hn := (mem_filter.mp he).2
    rw [realizes_hull] at hn
    obtain ⟨t, ht⟩ := not_forall.mp hn
    exact ⟨t, fun a ha ne => lt_of_not_ge fun hle =>
      ht ⟨a, mem_erase.mpr ⟨ne, (hull s).le_closure A ha⟩, hle⟩⟩

theorem reconstruction (exp : Experiment s) (A B : Finset X) :
    Seen s A = Seen s B ↔ ∀ x, Winner s A x ↔ Winner s B x := by
  rw [seen_iff_hull]
  simp only [winner_iff_extreme exp]
  constructor
  · intro h
    rw [h]
    exact fun _ => Iff.rfl
  · intro h
    have ae := composition_antiExchange exp (realizes_hull s)
    have same := congrArg (hull s) (Finset.ext h)
    rwa [extreme_generates ae ((hull s).idempotent A),
      extreme_generates ae ((hull s).idempotent B)] at same

/-- The precise finite classification, including the empty-family convention. -/
theorem classification (c : ClosureOperator (Finset X)) :
    (∃ (T : Type u) (p : T → X → ℝ), Experiment p ∧ Realizes p c) ↔
      c ∅ = ∅ ∧ AntiExchange c := by
  constructor
  · rintro ⟨T, p, exp, rep⟩
    refine ⟨?_, composition_antiExchange exp rep⟩
    obtain ⟨t⟩ := exp.available
    apply Finset.eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨a, ha, _⟩ := (rep _ _).mp hx t
    exact notMem_empty _ ha
  · rintro ⟨h0, ae⟩
    obtain ⟨f, exp, rep, _⟩ := (independent_iff_antiExchange h0).mpr ae
    exact ⟨_, score f, exp, rep⟩

theorem classification_bases (c : ClosureOperator (Finset X)) :
    (∃ (T : Type u) (p : T → X → ℝ), Experiment p ∧ Realizes p c) ↔
      c ∅ = ∅ ∧ LeastBases c := by
  rw [classification, antiExchange_iff_leastBases]

#print axioms seen_iff_hull
#print axioms winner_iff_extreme
#print axioms reconstruction
#print axioms classification
#print axioms classification_bases

end Replication
