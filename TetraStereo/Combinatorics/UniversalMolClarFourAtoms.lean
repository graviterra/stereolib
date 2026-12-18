import TetraStereo.Combinatorics.UniversalMolClarFourLinear

/-! # A real basis of rank-one Hermitian matrices

Use eᵢ + (1+i)eⱼ for every ordered pair of coordinate vectors.
This formula also handles diagonal pairs, with no choice of order.
-/
namespace TetraStereo.Clar.Four
open Finset Quantum Inertia
open scoped Classical ComplexConjugate
noncomputable section
variable {H : Type*}

def delta (i j : H) : ℂ := if j = i then 1 else 0

def atom (d : H × H) (j : H) : ℂ :=
  delta d.1 j + (1 + Complex.I) * delta d.2 j

variable [Fintype H]

def synth : (H × H → ℝ) →ₗ[ℝ] Obs H where
  toFun a x y := ∑ d, (a d : ℂ) * (conj (atom d x) * atom d y)
  map_add' a b := by
    funext x y
    simp [add_mul,sum_add_distrib]
  map_smul' c a := by
    funext x y
    simp [←Complex.coe_smul,mul_sum,mul_assoc]

theorem off_diag {x y : H} (ne : x ≠ y) (a : H × H → ℝ) :
    synth a x y = a (x,y) * (1 + Complex.I) + a (y,x) * (1 - Complex.I) := by
  let f (d : H × H) := (a d : ℂ) * (conj (atom d x) * atom d y)
  change ∑ d, f d = _
  rw [←add_sum_erase _ _ (mem_univ (x,y)),sum_eq_single_of_mem (y,x)
    (mem_erase.mpr ⟨by simp [ne],mem_univ _⟩)]
  · simp [f,atom,delta,ne,Ne.symm ne,sub_eq_add_neg]
  intro d hd ng
  have bad := (mem_erase.mp hd).1
  have k : atom d x = 0 ∨ atom d y = 0 := by
    by_cases l : x = d.1 ∨ x = d.2
    · right
      have m : y ≠ d.1 := by
        intro t
        rcases l with r|r
        · exact ne (r.trans t.symm)
        exact ng (Prod.ext t.symm r.symm)
      have n : y ≠ d.2 := by
        intro t
        rcases l with r|r
        · exact bad (Prod.ext r.symm t.symm)
        exact ne (r.trans t.symm)
      simp [atom,delta,m,n]
    left
    rw [not_or] at l
    simp [atom,delta,l.1,l.2]
  rcases k with k|k <;> simp [f,k]

theorem synth_inj : Function.Injective (synth (H := H)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  have off (x y : H) (ne : x ≠ y) : a (x,y) = 0 := by
    have e := congrFun (congrFun h x) y
    rw [off_diag ne] at e
    have r := congrArg Complex.re e
    have i := congrArg Complex.im e
    simp at r i
    linarith
  funext d
  obtain ⟨x,y⟩ := d
  by_cases ne : x = y
  · subst y
    have e : ∑ d, (a d : ℂ) * (conj (atom d x) * atom d x) = 0 := congrFun (congrFun h x) x
    rw [sum_eq_single_of_mem (x,x) (mem_univ _)] at e
    · have z : atom (x,x) x ≠ 0 := by
        intro zero
        have t := congrArg Complex.im zero
        simp [atom,delta] at t
      simpa [z] using e
    rintro ⟨i,j⟩ _ diff
    by_cases ij : i = j
    · subst j
      have dx : x ≠ i := by intro t;subst i;exact diff rfl
      simp [atom,delta,dx]
    rw [off i j ij,Complex.ofReal_zero,zero_mul]
  exact off _ _ ne

assert_kernel_only synth_inj
end
end TetraStereo.Clar.Four
