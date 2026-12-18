import TetraStereo.Combinatorics.UniversalMolClarStripeCollision
import TetraStereo.Combinatorics.UniversalMolClarNullity

/-! # Reading edge multiplicity with two X outcomes

All stored Z spins outside a prescribed pair are positive.
The two spins are on opposite sides and are both read at X+.
-/
namespace TetraStereo.Clar.Stripe
open Finset Columns MvPolynomial Equiv
open scoped Classical
noncomputable section
variable {I : Type*} {E : I → I → Prop}

def edgePoint (i j : I) : Sites I → ℂ :=
  Sum.elim (fun k => if k = j then 0 else 1) (fun k => if k = i then 0 else 1)

def edgeEvent (i j : I) : Event I :=
  ⟨edgePoint i j,fun k => by cases k <;> simp only [edgePoint,Sum.elim_inl,Sum.elim_inr] <;> split <;> simp [grid],
   [],by simp,by simp⟩

variable [Fintype I] {d e : Double E}
def Event.cost (w : Event I) := (univ.filter fun k => w.y k = 0).card

theorem edge_cost (i j : I) : (edgeEvent i j).cost = 2 := by
  have eq : (univ.filter fun k => (edgeEvent i j).y k = 0) =
      ({Sum.inl j,Sum.inr i} : Finset (Sites I)) := by
    ext k;cases k <;> simp [edgeEvent,edgePoint]
  rw [Event.cost,eq];simp

def edgeFactor (i j : I) (P : Perm I) : ℂ := if P i = j then 1/2 else 1/4

theorem edge_dimer (i j : I) (P : Perm I) :
    eval (edgePoint i j) (dimer P) = edgeFactor i j P := by
  let f (t : I) := eval (edgePoint i j) (bond (P t) t)
  have at_i : f i = 1/2 := by norm_num [f,bond,edgePoint]
  have at_j : f (P.symm j) = 1/2 := by norm_num [f,bond,edgePoint]
  have other (k : I) (h : k ≠ i) (g : k ≠ P.symm j) : f k = 1 := by
    have ne : P k ≠ j := fun u => g (P.eq_symm_apply.mpr u)
    norm_num [f,bond,edgePoint,h,ne]
  rw [dimer,map_prod,edgeFactor]
  change ∏ t, f t = _
  rw [← mul_prod_erase _ _ (mem_univ i),at_i]
  split
  next e =>
    have h : P.symm j = i := (P.eq_symm_apply.mpr e).symm
    rw [prod_eq_one (fun k hk => other k (mem_erase.mp hk).1 (h ▸ (mem_erase.mp hk).1)),mul_one]
  next ne =>
    have h : P.symm j ∈ univ.erase i :=
      mem_erase.mpr ⟨fun e => ne (P.eq_symm_apply.mp e.symm),mem_univ _⟩
    rw [←mul_prod_erase _ _ h,at_j,prod_eq_one (fun k hk =>
      other k (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1)]
    norm_num

theorem edge_column (i j : I) (d : Double E) :
    eval (edgePoint i j) (column d) =
      edgeFactor i j (pair d).1 * edgeFactor i j (pair d).2 := by
  rw [column,map_mul,edge_dimer,edge_dimer]

theorem separating (n : d ≠ e) :
    ∃ i j, eval (edgePoint i j) (column d) ≠ eval (edgePoint i j) (column e) := by
  by_contra! h
  apply n
  apply Subtype.ext
  rw [←d.property.choose_spec.2.2,←e.property.choose_spec.2.2]
  change code (pair d).1 (pair d).2 = code (pair e).1 (pair e).2
  funext i
  apply Sym2.eq_iff.mpr
  have same (j : I) : (pair d).1 i = j ∨ (pair d).2 i = j ↔
      (pair e).1 i = j ∨ (pair e).2 i = j := by
    have f := h i j
    rw [edge_column,edge_column] at f
    unfold edgeFactor at f
    split_ifs at f <;> norm_num at f <;> tauto
  have u := (same ((pair d).1 i)).mp (.inl rfl)
  have v := (same ((pair d).2 i)).mp (.inr rfl)
  have w := (same ((pair e).1 i)).mpr (.inl rfl)
  have x := (same ((pair e).2 i)).mpr (.inr rfl)
  grind

assert_kernel_only edge_dimer
assert_kernel_only separating
end
end TetraStereo.Clar.Stripe
