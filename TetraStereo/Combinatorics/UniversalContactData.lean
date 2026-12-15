import TetraStereo.Combinatorics.UniversalContactMotion
import TetraStereo.Combinatorics.UniversalContactCritical
import TetraStereo.Combinatorics.UniversalContactSamplingCap
import TetraStereo.Combinatorics.UniversalContactCompare

/-!
# Rational input for distance-constrained fans

Vertex and contact indices are typed. A supplied tip list must be
nonempty and exhaustive. Contacts apply exactly to the supplied edge
list, including possible loops and repetitions. Bounds are squared.
Empty bands are ordinary infeasibility. Positivity of l and every k
is the model guard. No Cartesian data is required for existence.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip Set HexagonCage.Runtime

structure Data (J E : Type) where
  xs : List J
  es : List E
  l : ℚ
  L : ℚ
  k : J → ℚ
  i : E → J
  j : E → J
  lo : E → ℚ
  hi : E → ℚ

namespace Data

variable {J E : Type} (D : Data J E)

def Valid := 0 < D.l ∧ ∀ r, 0 < D.k r

def Listed := D.xs ≠ [] ∧ ∀ r, r ∈ D.xs

def guardM : Meter Bool :=
  (unitOp (decide (0 < D.l))).and (forAll D.xs fun r => unitOp (decide (0 < D.k r)))

def peakQ := (peakM D.k D.xs).out

noncomputable section
def K (r : J) := (D.k r : ℝ)
def M := (D.peakQ : ℝ)
def top := 4 - D.M
def region := System D.l D.L D.K
  (Contacts D.es D.i D.j (fun e => D.lo e) (fun e => D.hi e))
def accepts (b : J → Bool) (s : ℝ) :=
  FitsBands D.es D.i D.j (fun e => D.lo e) (fun e => D.hi e) D.top D.K b s
end

theorem guardM_steps : D.guardM.steps = 2*D.xs.length+3 := by
  simp only [guardM,Meter.and,Meter.both,unitOp,forAll,cells_const,loop]
  ring

variable {D}

theorem guardM_iff (h : D.Listed) : D.guardM.out = true ↔ D.Valid := by
  simp only [guardM,Meter.and,Meter.both,forAll,unitOp,List.all_eq_true,
    Bool.and_eq_true,decide_eq_true_eq,Valid,h.2,forall_const]

theorem Valid.pos (v : D.Valid) : 0 < (D.l:ℝ) := by exact_mod_cast v.1

theorem Valid.hK (v : D.Valid) (r : J) : 0 < D.K r := by
  unfold K
  exact_mod_cast v.2 r

theorem Valid.peak (v : D.Valid) (h : D.Listed) : Peak D.K D.M := by
  obtain ⟨r,_,eq⟩ := peakM_hit D.xs D.k h.1 v.2
  have bound (i) : D.k i ≤ D.peakQ := ((peakM_le D.xs D.k D.peakQ).mp le_rfl).2 i (h.2 i)
  unfold M K
  exact ⟨fun i => by exact Rat.cast_le.mpr (bound i),r,congrArg (fun x : ℚ => (x:ℝ)) eq.symm⟩

theorem Valid.top_lt (v : D.Valid) (h : D.Listed) : D.top < 4 := (v.peak h).strict v.hK

theorem Valid.top_le (v : D.Valid) (h : D.Listed) (r : J) : D.top ≤ 4 - D.K r :=
  sub_le_sub_left ((v.peak h).1 r) 4

theorem Valid.solve (v : D.Valid) (h : D.Listed) :
    D.region.Nonempty ↔ ∃ s ∈ Icc (D.l:ℝ) (min (D.L:ℝ) D.top), ∃ b, D.accepts b s :=
  (v.peak h).solve v.pos v.hK

theorem cap_real (D : Data J E) :
    ((capM D.xs D.L D.k).out : ℝ) = min (D.L:ℝ) D.top := by
  rw [capM_out]
  unfold top M peakQ
  push_cast
  rfl

theorem Listed.finite (h : D.Listed) : Finite J :=
  Finite.of_finite_univ ((List.finite_toSet D.xs).subset fun j _ => h.2 j)

theorem Listed.inhabited (h : D.Listed) : Nonempty J := by
  obtain ⟨i,_⟩ := List.exists_mem_of_ne_nil D.xs h.1
  exact ⟨i⟩

assert_kernel_only guardM_steps
assert_kernel_only guardM_iff
assert_kernel_only Valid.peak
assert_kernel_only Valid.solve

end Data
end TetraStereo.Combinatorics.Universal.Flip.Fan
