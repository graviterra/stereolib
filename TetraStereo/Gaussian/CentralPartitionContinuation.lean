import TetraStereo.Gaussian.ScalarRealMeasure
import TetraStereo.Gaussian.ScalarColumnPolynomial

/-!
# Graviterra — extending an observation through a visible recurrence

An old recurrence of order n+1 appends a last coordinate to any old
test of length n+1. Its true trajectories extend with no loss, while
the rank charge does not increase at any fractional extension.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarIteration ScalarChain
variable {S : Hat.System} {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)}
  {P : Set (Index n Unit → Space S)} {b : Fin (n+1) → B}

def prolong (f : E →+* AddMonoid.End (Space S)) (b : Fin (n+1) → B)
    (P : Set (Index n Unit → Space S)) :=
  restrictInput (equation (coeffMaps f b)) prev P

theorem longer (r : Recurs B c b) :
    list (f c) P ⊆ select prev '' list (f c) (prolong f b P) := by
  intro v hv
  let w := fun p : Index (n+1) Unit => f (c ^ p.1.val) (v (0,p.2))
  have e : select prev w = v := by
    funext ⟨i,j⟩
    change f (c ^ i.val) (v (0,j)) = v (i,j)
    induction i using Fin.induction with
    | zero =>
      rw [Fin.val_zero,pow_zero,map_one]
      rfl
    | succ i ih =>
      rw [Fin.val_succ,pow_succ',map_mul]
      exact (congrArg (f c) ih).trans ((res_zero ..).mp hv.2 (i,j)).symm
  have h := eqn_column f r (fun j => v (0,j))
  exact ⟨w,⟨⟨h.1,show select prev w ∈ P from e.symm ▸ hv.1⟩,h.2⟩,e⟩

variable (hd : InAmbient (ambient S) D) (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (hp : D.has P) (hq : D.has (prolong f b P))
include hd hp hq

theorem prolong_charge {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    charge t (prolong f b P) ≤ rank P := by
  have le : rank (select prev '' prolong f b P) ≤ rank P :=
    mono (ranks S) (image_has (select_has (ambient S).alg _) (hd hq)) (hd hp)
      (image_subset_iff.mpr (fun _ h => h.2))
  have e : rank (prolong f b P) = rank (select prev '' prolong f b P) :=
    select_rank (ranks S) (hd hq) prev (fun v h => input_injective _ v h.1)
  exact (blend_le ht le (e.trans_le le)).trans_eq (by rw [blend]; ring)

include hc in
theorem prolong_rank (r : Recurs B c b) :
    rank (list (f c) P) ≤ rank (list (f c) (prolong f b P)) := by
  have k := labeled hc (hd hq)
  have e : rank (list (f c) (prolong f b P)) =
      rank (select prev '' list (f c) (prolong f b P)) :=
    select_rank (ranks S) k prev (fun v h => input_injective _ v h.1.1)
  rw [e]
  exact mono (ranks S) (labeled hc (hd hp))
    (image_has (select_has (ambient S).alg _) k) (longer r)

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.longer
#print axioms Graviterra.CentralPartition.prolong_charge
#print axioms Graviterra.CentralPartition.prolong_rank
