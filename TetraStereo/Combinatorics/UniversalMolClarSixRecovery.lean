import TetraStereo.Combinatorics.UniversalMolClarSixInverse

/-! # Completing the Z table with supplementary moment rows -/
namespace TetraStereo.Clar.Six
open Finset Packed Columns MvPolynomial Stripe
open scoped Classical
noncomputable section
variable {n m k : ℕ} {g : Patch (Slots n)} {H : Holes (n+1)}
  {T : Fin m → List (Sites (Slots n))} {z : ℕ → Bits (Slots n)}

def jointRows (g : Patch (Slots n)) (H : Holes (n+1))
    (T : Fin m → List (Sites (Slots n))) (z : ℕ → Bits (Slots n)) :
    Menu k m → Double g.edge → ℂ :=
  Sum.elim (fun j d => entry d (z j.val)) (fun j d => testRow H (T j) (column d))

theorem full_rows {C : Fin m → Collision} {S : Fin m → Sparse m}
    (base : Stair g.edge k z) (two : zeros H = 2) (checks : ∀ j, verifyPair g H T (C j) = true)
    (inv : ∀ j, verifyInverse C (S j) j = true) : Free (jointRows (k := k) g H T z) := by
  intro a h
  have e (d : Double g.edge) :
      ∑ j : Fin k, a (.inl j) * entry d (z j.val) +
        ∑ j : Fin m, a (.inr j) * testRow H (T j) (column d) = 0 := by
    simpa only [Fintype.sum_sum_type,jointRows,Sum.elim_inl,Sum.elim_inr] using h d
  have extra : ∀ j : Fin m, a (.inr j) = 0 := by
    apply inverse_free inv (fun j => a (.inr j))
    intro l
    obtain ⟨d,f,s,p⟩ := collision_read two (checks l)
    have v := e d
    rw [s] at v
    have u := sub_eq_zero.mpr (add_left_cancel (v.trans (e f).symm))
    rw [←sum_sub_distrib] at u
    simp only [←mul_sub,p,mul_left_comm (a _) ((2:ℂ)^(C l).count),←mul_sum] at u
    exact (mul_eq_zero.mp u).resolve_left (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))
  simp only [extra,zero_mul,sum_const_zero,add_zero] at e
  rintro (i|i)
  · exact base.free (fun j => a (.inl j)) e i
  exact extra i

def allDoubles {I : Type*} [Fintype I] (E : I → I → Prop) : Fintype (Double E) := inferInstance

theorem recover_rows
    (basis : Free (jointRows (k := k) g H T z))
    (size : Nat.card (Double g.edge) ≤ k+m)
    {u v : Poly (Sites (Slots n))} (hu : Generated g.edge u) (hv : Generated g.edge v)
    (sameZ : ∀ x, eval (pt x) u = eval (pt x) v)
    (rows : ∀ i, testRow H (T i) u = testRow H (T i) v) : u = v := by
  letI : Fintype (Double g.edge) := allDoubles g.edge
  obtain ⟨a,p⟩ := Columns.coefficients hu
  obtain ⟨b,q⟩ := Columns.coefficients hv
  have van : ∀ d, (a-b) d = 0 := by
    apply basis.solve (by simpa [Menu] using size)
    rintro (i|i)
    · have w := sub_eq_zero.mpr (sameZ (z i.val))
      rw [p,q] at w
      simpa only [jointRows,Sum.elim_inl,map_sum,map_mul,eval_C,corner,
        Pi.sub_apply,sub_mul,sum_sub_distrib] using w
    have w := sub_eq_zero.mpr (rows i)
    rw [p,q,row_expansion,row_expansion] at w
    simpa only [jointRows,Sum.elim_inr,Pi.sub_apply,sub_mul,sum_sub_distrib] using w
  have ab := sub_eq_zero.mp (show a-b = 0 from funext van)
  rw [p,q,ab]

assert_kernel_only full_rows
assert_kernel_only recover_rows
end
end TetraStereo.Clar.Six
