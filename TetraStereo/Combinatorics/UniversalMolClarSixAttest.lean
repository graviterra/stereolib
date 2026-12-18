import TetraStereo.Combinatorics.UniversalMolClarSixInterference
import TetraStereo.Combinatorics.UniversalMolClarSixCertificate

/-! # Certifying a specified four-matching physical example

The same data used to prove row independence can also certify
legality, equality of the full Z diagonals, and an exact difference
of signed rows for the indicated four products of singlets.
-/
namespace TetraStereo.Clar.Six
open Packed Matching Columns Quantum
open scoped Classical
noncomputable section
variable {n m : ℕ} {D : Quad (Slots n)} {k : Collision}
  {g : Patch (Slots n)} {H : Holes (n+1)} {T : Fin m → List (Sites (Slots n))}

def Describes (k : Collision) (D : Quad (Slots n)) := ∀ i,
  D.p i = row n 5 k.left.p i ∧ D.q i = row n 5 k.left.q i ∧
  D.r i = row n 5 k.right.p i ∧ D.s i = row n 5 k.right.q i

theorem Describes.certify (e : Describes k D) (two : zeros H = 2)
    (h : verifyPair g H T k = true) :
    D.Legal g.edge ∧ D.Overlap ∧ ∀ i,
      testRow H (T i) D.contrast = (2:ℂ)^k.count * (difference k i.val : ℂ) := by
  simp only [verifyPair,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := verify_legal h.1.1
  obtain ⟨hc,hd⟩ := verify_legal h.1.2
  obtain ⟨P,p⟩ := valid ha
  obtain ⟨Q,q⟩ := valid hb
  obtain ⟨R,r⟩ := valid hc
  obtain ⟨S,s⟩ := valid hd
  have eq := same_entry ha hc p q r s h.2
  have a : D.p = P.val := Equiv.ext fun i => (e i).1.trans (congrFun p i).symm
  have b : D.q = Q.val := Equiv.ext fun i => (e i).2.1.trans (congrFun q i).symm
  have c : D.r = R.val := Equiv.ext fun i => (e i).2.2.1.trans (congrFun r i).symm
  have d : D.s = S.val := Equiv.ext fun i => (e i).2.2.2.trans (congrFun s i).symm
  refine ⟨⟨a.symm ▸ P.property,b.symm ▸ Q.property,c.symm ▸ R.property,d.symm ▸ S.property⟩,?_,?_⟩
  · intro x
    rw [a,b,c,d,bond_product P Q,bond_product R S,eq]
  intro i
  rw [Quad.contrast,a,b,c,d,Columns.factor _ _ (duo P Q) rfl,Columns.factor _ _ (duo R S) rfl,
    row_sub,side_read two h.1.1 p q,side_read two h.1.2 r s,difference,Int.cast_sub,mul_sub]

assert_kernel_only Describes.certify
end
end TetraStereo.Clar.Six
