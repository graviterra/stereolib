import TetraStereo.Combinatorics.UniversalMolClarBenzo
import TetraStereo.Combinatorics.UniversalMolClarCouplings

/-! # Calibrating the entire one-axis table at one nonzero corner -/
namespace TetraStereo.Clar
open Columns MvPolynomial Matching Finset
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {x : Bits I}
  {f g h : Poly (Sites I)} {a b : Coeff E}

theorem BornEq.corners (k : BornEq f g) : SameCorners f g :=
  fun z => k [] (by simp) _ (point_grid z) (by simp)

theorem SameCorners.link (k : SameCorners f g) (j : SameCorners g h) : SameCorners f h :=
  fun z => (k z).trans (j z)
theorem SameCorners.flip (k : SameCorners f g) : SameCorners g f := fun z => (k z).symm

theorem SameCorners.ratio (k : SameCorners f g) (z : Bits I) :
    Complex.normSq (eval (pt z) f) / total f = Complex.normSq (eval (pt z) g) / total g := by
  have e := k z
  simp only [prob,minus,mul_div_assoc] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)) e

theorem SameCorners.nz (k : SameCorners f g) (t : Thin f) (n : eval (pt x) f ≠ 0) :
    eval (pt x) g ≠ 0 := by
  have p := div_pos (Complex.normSq_pos.mpr n) (total_pos t (fun e => n (by rw [e,map_zero])))
  intro z
  rw [k.ratio,z,map_zero,zero_div] at p
  exact lt_irrefl _ p

theorem SameCorners.raw (k : SameCorners f g) (t : Thin f)
    (u : Based (pt x) f) (v : Based (pt x) g) : Ear.Test Ear.Equal f g := by
  have m := k.ratio x
  rw [show eval (pt x) f = 1 from u,show eval (pt x) g = 1 from v,
    map_one,one_div,one_div,inv_inj] at m
  intro z
  have e := k.ratio z
  rw [←m] at e
  exact (div_left_inj' (total_pos t u.ne).ne').mp e

theorem BondSpace.synth (h : BondSpace E f) : ∃ a : Coeff E, wave a = f := by
  obtain ⟨a,ha⟩ := (outcomes_iff f (Columns.thin h)).mpr h
  exact ⟨a,corners_ext (Columns.thin (wave_in a)) (Columns.thin h)
    (fun z => congrFun ((wave_eval a).trans ha) z)⟩

theorem Matching.equal_iff (u : Based (pt x) (wave a)) (v : Based (pt x) (wave b)) :
    EqualZ a b ↔ SameCorners (wave a) (wave b) := by
  have iff : EqualZ a b ↔ Ear.Test Ear.Equal (wave a) (wave b) := by
    unfold EqualZ
    rw [←wave_eval,←wave_eval]
    rfl
  rw [iff]
  constructor
  · intro k
    have m : total (wave a) = total (wave b) := sum_congr rfl fun z _ => k z
    intro z
    rw [prob,prob,minus,minus,m,show Complex.normSq (eval (pt z) (wave a)) = _ from k z]
  exact fun k => k.raw (Columns.thin (wave_in a)) u v

theorem Based.full (b : Based (pt x) f) (bg : Based (pt x) g) (t : Thin f) (u : Thin g) :
    BornEq f g ↔ normSq f = normSq g := by
  refine ⟨fun h => Ear.raw (h.corners.raw t b bg) b.ne t u h, ?_⟩
  exact fun h => ((readout t u).mpr h).born t u

omit [Fintype I] in
theorem Based.conjugate (b : Based (pt x) f) : Based (pt x) (bar f) := by
  unfold Based at *
  rw [evalBar (realGrid (point_grid _)),b,map_one]

theorem BondSpace.conjugate (h : BondSpace E f) : BondSpace E (bar f) := by
  obtain ⟨a,rfl⟩ := h.synth
  convert wave_in (fun P => conj (a P)) using 1
  simp [wave,bar_dimer,show ∀ z : ℂ, bar (C z : Poly (Sites I)) = C (conj z) by simp [bar]]

def ZList (E : I → I → Prop) (x : Bits I) (f : Poly (Sites I)) (S : Finset (Poly (Sites I))) :=
  ∀ g, g ∈ S ↔ Based (pt x) g ∧ BondSpace E g ∧ SameCorners g f

def ZBound (E : I → I → Prop) (n : ℕ) :=
  ∀ x f, Based (pt x) f → BondSpace E f →
    ∃ S : Finset (Poly (Sites I)), S.card ≤ 2^n ∧ ZList E x f S

assert_kernel_only SameCorners.raw
assert_kernel_only Matching.equal_iff
assert_kernel_only Based.full
assert_kernel_only BondSpace.conjugate
end
end TetraStereo.Clar
