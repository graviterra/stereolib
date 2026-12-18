import TetraStereo.Combinatorics.UniversalMolClarRowBasis

/-! # Completing the one-axis rows with a second setting

The extra rows are tested on differences invisible to the entire
one-axis table. Normalization replaces the final one-axis pivot.
-/
namespace TetraStereo.Clar.Packed
open Finset Columns MvPolynomial Stripe
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop} {n m : ℕ}
  {z : ℕ → Bits I} {y : Fin m → Sites I → ℂ}

abbrev Menu (n m : ℕ) := Fin n ⊕ Fin m

def point (z : ℕ → Bits I) (y : Fin m → Sites I → ℂ) : Menu n m → Sites I → ℂ :=
  Sum.elim (fun k => pt (z k.val)) y

variable [Fintype I]

def Augment (E : I → I → Prop) (y : Fin m → Sites I → ℂ) :=
  ∀ k, ∃ d e : Double E, entry d = entry e ∧
    eval (y k) (column d) ≠ eval (y k) (column e) ∧
    ∀ j < k, eval (y j) (column d) = eval (y j) (column e)

def design (E : I → I → Prop) (z : ℕ → Bits I) (y : Fin m → Sites I → ℂ)
    (i : Option (Menu n m)) (d : Double E) :=
  Option.elim i (traceZ (column d)) fun j => eval (point z y j) (column d)

omit [Fintype I] in
theorem Stair.free (hz : Stair E n z) :
    Free (fun (k : Fin n) (d : Double E) => entry d (z k.val)) := by
  intro a h
  by_contra! bad
  obtain ⟨i,ne⟩ := bad
  obtain ⟨k,hk,hi⟩ := (univ.filter fun j => a j ≠ 0).exists_max_image id
    ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨d,hit,earlier⟩ := hz k.val (by omega)
  have r := h d
  rw [sum_eq_single_of_mem k (mem_univ _)] at r
  · simp [entry,hit,(mem_filter.mp hk).2] at r
  intro j _ jk
  by_cases t : a j = 0
  · rw [t,zero_mul]
  have l : j < k := lt_of_le_of_ne (hi j (mem_filter.mpr ⟨mem_univ _,t⟩)) jk
  simp [entry,earlier j l]

theorem Augment.only (h : Augment E y) (a : Option (Menu n m) → ℂ)
    (rel : ∀ d e : Double E, entry d = entry e →
      rowMap (design E z y) a d = rowMap (design E z y) a e) :
    ∀ j, a (some (.inr j)) = 0 := by
  by_contra! bad
  obtain ⟨i,ne⟩ := bad
  obtain ⟨k,hk,hi⟩ := (univ.filter fun j => a (some (.inr j)) ≠ 0).exists_max_image id
    ⟨i,mem_filter.mpr ⟨mem_univ _,ne⟩⟩
  obtain ⟨d,e,same,split,off⟩ := h k
  have tt : traceZ (column d) = traceZ (column e) := by simp only [traceZ,corner,same]
  have diff := rel d e same
  simp only [rowMap,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_option,
    Fintype.sum_sum_type,design,Option.elim_none,Option.elim_some,
    point,Sum.elim_inl,Sum.elim_inr,corner] at diff
  rw [tt,same] at diff
  have q := sub_eq_zero.mpr (add_left_cancel (add_left_cancel diff))
  rw [←sum_sub_distrib,sum_eq_single_of_mem k (mem_univ _),←mul_sub] at q
  · exact mul_ne_zero (mem_filter.mp hk).2 (sub_ne_zero.mpr split) q
  intro j _ jk
  by_cases zero : a (some (.inr j)) = 0
  · simp [zero]
  have l : j < k := lt_of_le_of_ne (hi j (mem_filter.mpr ⟨mem_univ _,zero⟩)) jk
  rw [off j l,sub_self]

theorem Augment.free (h : Augment E y) (hz : Stair E (n+1) z) :
    Free (design (n := n) E z y) := by
  intro a t
  have total (d : Double E) : a none * traceZ (column d) +
      ((∑ j : Fin n, a (some (.inl j)) * entry d (z j.val)) +
       (∑ j : Fin m, a (some (.inr j)) * eval (y j) (column d))) = 0 := by
    simpa only [Fintype.sum_option,Fintype.sum_sum_type,design,Option.elim_none,Option.elim_some,
      point,Sum.elim_inl,Sum.elim_inr,corner] using t d
  have extra := h.only (z := z) a (fun d e _ => (t d).trans (t e).symm)
  simp only [extra,zero_mul,sum_const_zero,add_zero] at total
  have mass : a none = 0 := by
    obtain ⟨d,_,off⟩ := hz n (by omega)
    have k := total d
    have vanish (j : Fin n) : entry d (z j.val) = 0 := if_neg (off _ j.isLt)
    simp only [vanish,mul_zero,sum_const_zero,add_zero] at k
    exact (mul_eq_zero.mp k).resolve_right (trace_column _)
  simp only [mass,zero_mul,zero_add] at total
  rintro (_|j)
  · exact mass
  cases j with
  | inl j =>
    exact Stair.free (n := n) (z := z)
      (E := E) (fun k hk => hz k (by omega)) (fun k => a (some (.inl k))) total j
  | inr j => exact extra j

assert_kernel_only Augment.free
end
end TetraStereo.Clar.Packed

