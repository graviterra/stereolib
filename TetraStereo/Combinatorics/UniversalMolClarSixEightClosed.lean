import TetraStereo.Combinatorics.UniversalMolClarSixEightRow

/-! # Closed incidence for secants and tangents in low degree
-/
namespace TetraStereo.Clar.Six.Eight
open Finset Curve Frame
open scoped ComplexConjugate
open scoped Classical
noncomputable section


open Polynomial
variable {k : ℕ} {D : Type*} [TopologicalSpace D]
  {U V : D → Boxed k} {Z : D → ℂ}

theorem coeff_all (h : Continuous U) (i : ℕ) :
    Continuous (fun x => (body (U x)).coeff i) := by
  by_cases p : i ≤ k
  · exact coeff_cont h ⟨i,Nat.lt_succ_of_le p⟩
  simp only [coeff_eq_zero_of_natDegree_lt ((body_degree _).trans_lt (not_le.mp p))]
  exact continuous_const

theorem w_cont (h : Continuous U) (g : Continuous V) (i j : ℕ) :
    Continuous (fun x => w (body (U x)) (body (V x)) i j) :=
  Complex.continuous_re.comp (((coeff_all h i).mul (coeff_all g j)).sub
    ((coeff_all g i).mul (coeff_all h j)))

theorem test_cont (h : Continuous U) (g : Continuous V) (z : Continuous Z) :
    Continuous (fun x => test (body (U x)) (body (V x)) (Z x)) := by
  have a := w_cont h g 0 1
  have b := w_cont h g 0 2
  have c := w_cont h g 0 3
  have d := w_cont h g 1 2
  have e := w_cont h g 1 3
  have f := w_cont h g 2 3
  unfold test row
  simp only [Complex.normSq_apply]
  fun_prop

abbrev Five := Fin 5 → ℂ

def Incident (k : ℕ) (s : Finset (Fin 5)) (Z : Five) :=
  ∃ r : Boxed k × Boxed k, (∀ i : s, test (body r.1) (body r.2) (Z i) = 0) ∧
    ∃ i j : Fin (k+1), Pins (body r.1) (body r.2) i j

theorem incident_closed (k : ℕ) (s : Finset (Fin 5)) :
    IsClosed {Z | Incident k s Z} := by
  let T := {x : Five × (Boxed k × Boxed k) |
    (∀ i : s, test (body x.2.1) (body x.2.2) (x.1 i) = 0) ∧
    ∃ i j : Fin (k+1), Pins (body x.2.1) (body x.2.2) i j}
  have e : {Z | Incident k s Z} = Prod.fst '' T := by
    ext Z
    exact ⟨fun ⟨r,h⟩ => ⟨(Z,r),h,rfl⟩,by rintro ⟨⟨W,r⟩,h,rfl⟩; exact ⟨r,h⟩⟩
  rw [e]
  apply isClosedMap_fst_of_compactSpace
  unfold T
  rw [Set.setOf_and,Set.setOf_forall,Set.setOf_exists]
  refine IsClosed.inter (isClosed_iInter fun i =>
    isClosed_eq (test_cont continuous_snd.fst continuous_snd.snd
      ((continuous_apply i.val).comp continuous_fst)) continuous_const)
      (isClosed_iUnion_of_finite fun i => ?_)
  rw [Set.setOf_exists]
  exact isClosed_iUnion_of_finite fun j =>
    pins_closed continuous_snd.fst continuous_snd.snd i j

assert_kernel_only incident_closed
end
end TetraStereo.Clar.Six.Eight
