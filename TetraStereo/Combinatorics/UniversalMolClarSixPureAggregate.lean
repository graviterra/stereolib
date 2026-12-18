import TetraStereo.Combinatorics.UniversalMolClarSixPureDistance

/-! # A shortest real pairing discrepancy survives aggregation

Even with an unrestricted mixed competitor there is no cancellation
at a pair of minimum discrepancy distance. An active alternative
orientation would force both endpoints to agree with it.
-/
namespace TetraStereo.Clar.Six.Pure
open Finset Matching Columns
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {r : ℕ}

def aggregate (a : Coeff E) (b : Fin r → Coeff E) (d : Double E) :=
  coupling a d - ∑ i, coupling (b i) d

theorem double_dot (a : Coeff E) (d : Double E) :
    2 * coupling a d =
      ∑ t : Drawing E × Drawing E, if duo t.1 t.2 = d then dot (a t.1) (a t.2) else 0 := by
  have h : coupling a d =
      ∑ t : Drawing E × Drawing E, if duo t.1 t.2 = d then a t.2 * conj (a t.1) else 0 := by
    rw [coupling,←Equiv.sum_comp (Equiv.prodComm (Drawing E) (Drawing E))]
    apply sum_congr rfl
    intro t _
    simp only [Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap,duo_comm t.2 t.1]
  rw [two_mul]
  conv_lhs => rhs;rw [h]
  rw [coupling,←sum_add_distrib]
  apply sum_congr rfl
  intro t _
  split <;> simp [dot]

theorem twice (a : Coeff E) (b : Fin r → Coeff E) (d : Double E) :
    2 * aggregate a b d =
      ∑ t : Drawing E × Drawing E, if duo t.1 t.2 = d then gap a b t.1 t.2 else 0 := by
  rw [aggregate,mul_sub,mul_sum,double_dot]
  simp_rw [double_dot]
  conv_lhs => rhs;rw [sum_comm]
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  by_cases h : duo t.1 t.2 = d <;> simp [h,gap]

variable {a : Coeff E} {b : Fin r → Coeff E} {p q : Drawing E} {d : Double E}

theorem member (h : aggregate a b d ≠ 0) :
    ∃ p q, duo p q = d ∧ gap a b p q ≠ 0 := by
  by_contra! bad
  have e := twice a b d
  apply mul_ne_zero (by norm_num : (2:ℂ) ≠ 0) h
  rw [e]
  apply sum_eq_zero
  intro t _
  split
  next ht => exact bad _ _ ht
  rfl

variable [DecidableEq I]

structure Shortest (a : Coeff E) (b : Fin r → Coeff E) (p q : Drawing E) : Prop where
  bad : gap a b p q ≠ 0
  near : ∀ u v, distance u v < distance p q → gap a b u v = 0

theorem shortest (h : gap a b p q ≠ 0) : ∃ u v, Shortest a b u v := by
  let S := univ.filter fun t : Drawing E × Drawing E => gap a b t.1 t.2 ≠ 0
  obtain ⟨t,k,e⟩ := S.exists_min_image (fun t => distance t.1 t.2)
    ⟨(p,q),mem_filter.mpr ⟨mem_univ _,h⟩⟩
  refine ⟨t.1,t.2,(mem_filter.mp k).2,?_⟩
  intro u v l
  by_contra n
  exact l.not_ge (e (u,v) (mem_filter.mpr ⟨mem_univ _,n⟩))

theorem Shortest.value (h : Shortest a b p q) (k : Balanced a b) :
    aggregate a b (duo p q) = gap a b p q := by
  have ne : p ≠ q := by rintro rfl; exact h.bad (k.diagonal p)
  have mid (x y : Drawing E) (e : duo x y = duo p q) :
      x = p ∨ x = q ∨ a x = 0 := by
    by_cases n : x = p
    · exact .inl n
    by_cases m : x = q
    · exact .inr (.inl m)
    obtain ⟨c,d⟩ := between e n m
    refine .inr (.inr (by_contra fun nz => ?_))
    exact h.bad (k.trans nz (h.near _ _ c) (h.near _ _ d))
  have first : coupling a (duo p q) = dot (a p) (a q) :=
    pinned ne fun x y e => (mid x y e).imp_right (Or.imp_right Or.inl)
  have next (i) : coupling (b i) (duo p q) = dot (b i p) (b i q) :=
    pinned ne fun x y e => (mid x y e).imp_right (Or.imp_right fun u => .inl (k.inactive u i))
  simp only [aggregate,gap,first,next]

assert_kernel_only member
assert_kernel_only Shortest.value
end
end TetraStereo.Clar.Six.Pure
