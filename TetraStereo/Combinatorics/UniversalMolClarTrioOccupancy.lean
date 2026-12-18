import TetraStereo.Combinatorics.UniversalMolClarTrioGeometry

/-! # A forced bond supplies the missing coefficient

If tag one and tag two both occur then each of the two layers can
use edge vb. In every tag-zero term the same two layers must use va.
Changing the spectator at a consequently multiplies this entire
slice by a common nonzero scalar.
-/
namespace TetraStereo.Clar.Trio
open Finset Four Matching
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} {E : I → I → Prop} {c : Chart E} {S : Finset (Pair E)}
  {v u a b : I} {d e f : Pair E}

theorem force (h : Local c S v u a b) (p : Pair E → Drawing E)
    (pr : ∀ (d e : Pair E) i j, combined d i j = combined e i j → mult (p d) i j = mult (p e) i j)
    (hd : d ∈ S) (he : e ∈ S) (m : (p d).val v ≠ b) (n : (p e).val v = b) :
    (p d).val v = a := by
  apply Or.resolve_right (h.k.row _ ?_) m
  refine ⟨d,hd,e,he,fun same => ?_⟩
  have t := pr d e v _ same
  simp [mult,n,m] at t

theorem occupied (h : Local c S v u a b)
    (he : e ∈ S) (te : tag e v b = 1) (hf : f ∈ S) (tf : tag f v b = 2)
    (hd : d ∈ S) (td : tag d v b = 0) : d.1.val v = a ∧ d.2.val v = a := by
  have p := congrArg first td
  have q := congrArg second td
  have r := congrArg first te
  have s := congrArg second tf
  have u₀ : first 0 = false := rfl
  have u₁ : second 0 = false := rfl
  have u₂ : first 1 = true := rfl
  have u₃ : second 2 = true := rfl
  simp only [tag,fst,snd,u₀,u₁,u₂,u₃,uses,decide_eq_false_iff_not,decide_eq_true_eq] at p q r s
  exact ⟨force h Prod.fst (fun _ _ _ _ k => (project k).1) hd he (Ne.symm p) r.symm,
    force h Prod.snd (fun _ _ _ _ k => (project k).2) hd hf (Ne.symm q) s.symm⟩

variable [Fintype I]

theorem change_a (c : Chart E) (z : Bits I) (a v : I) (bit : Bool) :
    ∃ y : Bits I, y (.inl a) = bit ∧ (∀ i, y (.inr i) = z (.inr i)) ∧
      ∃ g : ℂ, g ≠ 0 ∧ ∀ d : Pair E, d.1.val v = a → d.2.val v = a →
      ordered (edge c y) d = g * ordered (edge c z) d := by
  let y := Sum.elim (Function.update (fun j => z (.inl j)) a bit) (fun i => z (.inr i))
  let t := edge c y v a / edge c z v a
  have tn : t ≠ 0 := div_ne_zero (edge_ne _ _ _ _) (edge_ne _ _ _ _)
  refine ⟨y,by simp only [y,Sum.elim_inl,Function.update_self],fun _ => rfl,t * conj t,mul_ne_zero tn (by simp [tn]),?_⟩
  have local_eq (P : Drawing E) (p : P.val v = a) :
      Oblique.term (edge c y) (mult P) = t * Oblique.term (edge c z) (mult P) := by
    rw [mono_term,mono_term,Oblique.pattern,Oblique.pattern,
      ←mul_prod_erase _ _ (mem_univ v),←mul_prod_erase _ (fun i => edge c z i (P.val i)) (mem_univ v),
      ←mul_assoc,p,show t * edge c z v a = edge c y v a from div_mul_cancel₀ _ (edge_ne _ _ _ _)]
    congr 1
    apply prod_congr rfl
    intro i hi
    have n : P.val i ≠ a := fun q => (mem_erase.mp hi).1 (P.val.injective (q.trans p.symm))
    simp only [edge,y,Sum.elim_inl,Sum.elim_inr,Function.update_of_ne n]
  intro d p q
  rw [ordered,ordered,local_eq _ p,local_eq _ q,map_mul]
  ring

assert_kernel_only occupied
assert_kernel_only change_a
end
end TetraStereo.Clar.Trio
