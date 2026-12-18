import TetraStereo.Combinatorics.UniversalMolClarMixedBasis

/-! # Exact dimension of the Z row space -/
namespace TetraStereo.Clar.Packed
open Finset Columns MvPolynomial Stripe Module
open scoped Classical
noncomputable section
variable {I U V : Type*} [Fintype U] {E : I → I → Prop} {n m : ℕ}
  {z : ℕ → Bits I} {y : Fin m → Sites I → ℂ}

theorem Free.independent {L : U → V → ℂ} (h : Free L) : LinearIndependent ℂ L := by
  apply Fintype.linearIndependent_iff.mpr
  intro a k
  apply h a
  intro d
  simpa [Finset.sum_apply] using congrFun k d

def ZRow (E : I → I → Prop) (z : Bits I) (d : Double E) := entry d z

def zRank (E : I → I → Prop) := finrank ℂ (Submodule.span ℂ (Set.range (ZRow E)))

theorem Stair.lower [Fintype I] (hz : Stair E n z) : n ≤ zRank E := by
  have e := finrank_span_eq_card hz.free.independent
  rw [Fintype.card_fin] at e
  rw [←e,zRank]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨j,rfl⟩
  exact ⟨z j.val,rfl⟩

variable [Fintype I]

def base (E : I → I → Prop) (z : ℕ → Bits I) (k : Option (Fin n)) (d : Double E) :=
  Option.elim k (traceZ (column d)) fun j => entry d (z j.val)

structure Census (E : I → I → Prop) (z : ℕ → Bits I) (n : ℕ) (y : Fin m → Sites I → ℂ) : Prop where
  z_rows : Stair E (n+1) z
  x_rows : Augment E y
  bound : Nat.card (Double E) ≤ n + m + 1

theorem Census.size (h : Census E z n y) : Nat.card (Double E) = n + m + 1 := by
  exact le_antisymm h.bound (by simpa [Menu] using (h.x_rows.free h.z_rows).card)

theorem Census.le (h : Census E z n y) :
    Nat.card (Double E) ≤ Fintype.card (Option (Menu n m)) := by
  simpa [Menu] using h.bound

theorem Census.row (h : Census E z n y) (u : Bits I) :
    ZRow E u ∈ LinearMap.range (rowMap (base (n := n) E z)) := by
  obtain ⟨a,e⟩ := (h.x_rows.free h.z_rows).full h.le (ZRow E u)
  have ex := h.x_rows.only (z := z) a (by
    intro d k v
    rw [e,ZRow,ZRow,v])
  refine ⟨fun i => a (i.map Sum.inl),?_⟩
  funext d
  have eq := congrFun e d
  simpa only [rowMap,LinearMap.coe_mk,AddHom.coe_mk,Fintype.sum_option,
    Fintype.sum_sum_type,design,Option.elim_none,Option.elim_some,Option.map_none,
    Option.map_some,point,Sum.elim_inl,Sum.elim_inr,base,corner,ex,zero_mul,
    sum_const_zero,add_zero] using eq

theorem Census.rank (h : Census E z n y) : zRank E = n + 1 := by
  refine le_antisymm ?_ h.z_rows.lower
  have sub : Submodule.span ℂ (Set.range (ZRow E)) ≤
      LinearMap.range (rowMap (base (n := n) E z)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,rfl⟩
    exact h.row u
  apply (Submodule.finrank_mono sub).trans
  exact (rowMap _).finrank_range_le.trans (by simp)

assert_kernel_only Census.rank
assert_kernel_only Census.size
end
end TetraStereo.Clar.Packed
