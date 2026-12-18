import TetraStereo.Combinatorics.UniversalMolClarSixHybridCheck

/-! # Six remaining expectations after four-site reductions

The first 33 rows of the second panel are four-site moments.
Consequently all four-site reductions can replace those rows,
leaving just six weight-six expectations at the original X pair.
-/
namespace TetraStereo.Clar.Patch50.Hybrid
open Six Packed Quantum MvPolynomial
open scoped Classical
noncomputable section

def otherWord (i : Fin 3) := observation 5 14 (otherZ i)
def panel (i : Fin 39) := Sum.elim extraWord otherWord (key i)
def lastSix (i : Fin 6) := panel ⟨33+i.val,by omega⟩

theorem panel_real (i : Fin 39) : RealWord (panel i) := by
  unfold panel
  cases key i
  · exact extra_real _
  exact labels_real _ _

theorem other_weight (i : Fin 3) : weight (otherWord i) = 4 := by
  obtain ⟨d,a,b,len⟩ := other_spec i
  rw [otherWord,weight_pair d (by decide) a b,len]

theorem panel_weight (i : Fin 39) : weight (panel i) = if i.val < 33 then 4 else 6 := by
  rw [panel,←width_ok]
  cases key i
  · exact extra_weight _
  exact other_weight _

theorem six_weight (i : Fin 6) : weight (lastSix i) = 6 := by
  rw [lastSix,panel_weight,if_neg (by simp)]

variable {r s : ℕ} {A : Ens (Bits Idx) r} {B : Ens (Bits Idx) s}

theorem solve (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (h : ∀ i, read A (matrix (panel i)) = read B (matrix (panel i))) :
    portrait A = portrait B := by
  have vanish (x : Bits Idx) : eval (pt x) (portrait A - portrait B) = 0 := by
    rw [map_sub,portrait_z,portrait_z,z,sub_self]
  obtain ⟨a,f⟩ := kernel_coordinates
    (subtract_generated (portrait_generated ha) (portrait_generated hb)) vanish
  have zero : ∀ j, a j = 0 := by
    apply (inverse_free inverse_ok).solve (by simp)
    intro i
    have hit := h i
    unfold panel at hit
    simp only [merged_ok i]
    cases e : key i with
    | inl k =>
      rw [e,Sum.elim_inl,extraWord] at hit
      obtain ⟨nd,p,q,_⟩ := spectator_spec k
      have d := row_difference (invariant_of_drawn ha) (invariant_of_drawn hb) z
        cut_sites (by decide) nd p q
      rw [hit,sub_self,mul_zero,f,kernel_test a
        (r := fun j => (difference (witnesses j) k.val : ℂ)) (trade_row k)] at d
      exact d
    | inr k =>
      rw [e,Sum.elim_inr,otherWord] at hit
      obtain ⟨nd,p,q,_⟩ := other_spec k
      have d := row_difference (invariant_of_drawn ha) (invariant_of_drawn hb) z
        other_sites (by decide) nd p q
      rw [hit,sub_self,mul_zero,f,kernel_test a
        (r := fun j => (difference (revised j) k.val : ℂ)) (other_row k)] at d
      exact d
  apply sub_eq_zero.mp
  rw [f]
  simp [kernelForm,zero]

theorem sufficient (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (h : ∀ i, read A (matrix (panel i)) = read B (matrix (panel i))) :
    Products A B := products_of_equal (solve ha hb z h)

theorem after_four (ha : Support.Drawn G.edge A) (hb : Support.Drawn G.edge B)
    (z : SameZ A B) (low : UpTo 4 A B)
    (h : ∀ i, read A (matrix (lastSix i)) = read B (matrix (lastSix i))) : Products A B := by
  apply sufficient ha hb z
  intro i
  by_cases p : i.val < 33
  · exact up_to_iff.mp low _ (by rw [panel_weight,if_pos p])
  let k : Fin 6 := ⟨i.val - 33,by omega⟩
  have e : i = ⟨33+k.val,by omega⟩ := Fin.ext (by simp only [k];omega)
  rw [e]
  exact h k

assert_kernel_only panel_weight
assert_kernel_only sufficient
assert_kernel_only after_four
end
end TetraStereo.Clar.Patch50.Hybrid
