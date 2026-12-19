import TetraStereo.Combinatorics.UniversalRingBoundaryRegistration
import TetraStereo.Combinatorics.UniversalRingBoundaryMetric

/-!
# A single registration of the entire marked ring system

The scan is a coset of a cyclic action. It can permute sites in several
rings simultaneously and fix sites off the rings. The generator need
not preserve the graph. Each candidate must pass atom colors, directed
bond colors and all squared distances under one common permutation.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Scan
open Universal.Choice.Orbit Equiv HexagonStrip
noncomputable section

structure Sweep (n : ℕ) (I : Type) where
  step : ZMod n → Perm I
  zero : ∀ i, step 0 i = i
  add : ∀ a b i, step (a+b) i = step a (step b i)
  base : Perm I

variable {I : Type} {n : ℕ} [NeZero n] (s : Sweep n I)

def candidate (k : ZMod n) : Perm I := s.base * s.step (-k)

omit [NeZero n] in
theorem match_site (k j : ZMod n) (i : I) :
    candidate s (k-j) i = candidate s k (s.step j i) := by
  simp only [candidate, Perm.mul_apply, ← s.add, show -(k-j) = -k+j by abel]

abbrev Channel (I : Type) := Fin 3 × I × I

def panel (m : Marking I) (D : Table I) (c : Fin 3) (i j : I) : ℝ :=
  if c = 0 then (m.kind i : ℝ) else if c = 1 then (m.bond i j : ℝ) else D (i,j)

variable (m : Marking I) (D : Table I)

theorem panel_iff (g : Perm I) :
    (∀ c i j, panel m D c (g i) (g j) = panel m D c i j) ↔
      Allowed m g ∧ Preserved D g := by
  constructor
  · intro h
    exact ⟨⟨fun i => by simpa [panel] using h 0 i i,
      fun i j => by simpa [panel] using h 1 i j⟩,
      fun i j => by simpa [panel] using h 2 i j⟩
  · rintro ⟨⟨hk,hb⟩,hd⟩ c i j
    simp only [panel,hk,hb,hd i j]

def sample (g : ZMod n → Perm I) (r : Channel I) (j : ZMod n) :=
  panel m D r.1 (g j r.2.1) (g j r.2.2)

omit [NeZero n] in
theorem register_iff (k : ZMod n) :
    (∀ r j, sample m D (candidate s) r (k-j) = sample m D s.step r j) ↔
      Allowed m (candidate s k) ∧ Preserved D (candidate s k) := by
  rw [← panel_iff]
  constructor
  · intro h c i j
    simpa [sample,s.zero] using h (c,i,j) 0
  · rintro h ⟨c,i,j⟩ l
    simp only [sample,match_site,h]

/-- Only single-mode and two-mode frontier tests enter this predicate. -/
def passes (P : Powers n) :=
  Frontiers (sample m D s.step) (sample m D (candidate s)) P

theorem passes_iff [Fintype I] (P : Powers n) :
    passes s m D P ↔
      ∃ k : ZMod n, Allowed m (candidate s k) ∧ Preserved D (candidate s k) := by
  rw [passes, frontiers_iff]
  simp only [register_iff]
  constructor
  · rintro ⟨k,hk⟩
    exact ⟨_,hk⟩
  · rintro ⟨k,hk⟩
    refine ⟨⟨k.val,k.val_lt⟩,?_⟩
    simpa using hk

theorem spatial_iff [Fintype I] (p : I → V) (P : Powers n) :
    passes s m (table p) P ↔ ∃ k : ZMod n, Allowed m (candidate s k) ∧
      ∃ R : UniversalStereo.Path.Motion, ∀ i, R (p i) = p (candidate s k i) := by
  simp only [passes_iff,preserved_iff]

assert_kernel_only match_site
assert_kernel_only panel_iff
assert_kernel_only register_iff
assert_kernel_only passes_iff
assert_kernel_only spatial_iff

end
end TetraStereo.Combinatorics.RingBoundary.Scan
