import TetraStereo.Combinatorics.UniversalMolClarSixPureCalibration

/-! # What each local order reads on the disk -/
namespace TetraStereo.Clar.Patch50.Rigidity
open Six Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section

variable {r s : ℕ} {A : Ens State r} {B : Ens State s} {x y : ℝ} {z w : ℂ}

abbrev Pauli := Quantum.Word (Sites Idx)
def query (p : Pauli) := Six.probe (matrix p)

theorem query_iff (p : Pauli) :
    query p (gram A) = query p (gram B) ↔ read A (matrix p) = read B (matrix p) := by
  rw [query,←Complex.ofReal_inj,apply_probe,apply_probe]

theorem re_low {p : Pauli} (k : weight p ≤ 3) : realSlope (query p) = 0 := by
  have e := (query_iff (A := Circle.ensemble 1) (B := Circle.ensemble (-1)) p).mpr
    (Circle.all_three (by simp) (by simp) (by simp) k)
  rw [circle_gram,circle_gram] at e
  simp only [map_one,Complex.normSq_neg] at e
  have t := (response_iff _ _ _ _ _).mp e
  norm_num [Complex.mul_re,Complex.mul_im] at t
  linarith

theorem im_of_equal {p : Pauli} (h :
    Circle.moment Complex.I p = Circle.moment (-Complex.I) p) : imagSlope (query p) = 0 := by
  have e := (query_iff (A := Circle.ensemble Complex.I) (B := Circle.ensemble (-Complex.I)) p).mpr h
  rw [circle_gram,circle_gram] at e
  simp only [Complex.normSq_neg] at e
  have t := (response_iff _ _ _ _ _).mp e
  norm_num [Complex.mul_re,Complex.mul_im] at t
  linarith

theorem im_low {p : Pauli} (k : weight p ≤ 2) : imagSlope (query p) = 0 :=
  im_of_equal (Circle.all_two (by simp) (by simp) k)

theorem im_real {p : Pauli} (k : RealWord p) : imagSlope (query p) = 0 :=
  im_of_equal (by simpa only [Complex.conj_I] using Circle.real_conj Complex.I k)

variable (a : gram A = block x y z) (b : gram B = block x y w)
include a b

theorem word_iff (p : Pauli) :
    read A (matrix p) = read B (matrix p) ↔
      z.re * realSlope (query p) + z.im * imagSlope (query p) =
      w.re * realSlope (query p) + w.im * imagSlope (query p) := by
  rw [←query_iff,a,b,response_iff]

theorem test_iff (d : Bool) :
    read A (matrix (Circle.test d)) = read B (matrix (Circle.test d)) ↔
    (if d then z.re = w.re else z.im = w.im) := by
  rw [←query_iff,a,b]
  exact test_equal

theorem disk_products : Products A B ↔ z.re = w.re := by
  rw [products_iff]
  refine ⟨fun h => (test_iff a b true).mp (h _ Circle.real_word),?_⟩
  intro e p k
  rw [word_iff a b,im_real k,e,mul_zero,mul_zero]

theorem disk_profile (t : ℕ) : UpTo t A B ↔
    (3 ≤ t → z.im = w.im) ∧ (4 ≤ t → z.re = w.re) := by
  rw [up_to_iff]
  constructor
  · intro h
    exact ⟨fun k => (test_iff a b false).mp (h _ (Circle.test_weight.1.trans_le k)),
      fun k => (test_iff a b true).mp (h _ (Circle.test_weight.2.trans_le k))⟩
  rintro ⟨i,j⟩ p k
  rw [word_iff a b]
  by_cases f : t ≤ 2
  · rw [im_low (k.trans f),re_low (k.trans (by omega))]
    simp
  rw [i (by omega)]
  by_cases g : t ≤ 3
  · rw [re_low (k.trans g),mul_zero,mul_zero]
  rw [j (by omega)]

theorem patch_recovers
    (e : partialTrace A Circle.patch = partialTrace B Circle.patch) : gram A = gram B := by
  have h (d : Bool) := (test_iff a b d).mp (partial_iff.mp e _ (Circle.patch_contains d))
  rw [a,b,Complex.ext (show z.re = w.re from h true) (show z.im = w.im from h false)]

assert_kernel_only disk_products
assert_kernel_only disk_profile
assert_kernel_only patch_recovers
end
end TetraStereo.Clar.Patch50.Rigidity
