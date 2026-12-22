import TetraStereo.Gaussian.CentralPartitionCoordinates
import TetraStereo.Gaussian.ColumnInvariantInterpolation

/-!
# Graviterra — extracting one central row by elimination

If individual inputs of a tuple can be lifted with all other inputs
zero, subtract those lifts. The remaining output is a vertical value.
After projecting off the vertical fibre, the original output is a sum
of central maps of the individual inputs.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set ScalarTerms
open scoped Classical
variable {V I : Type} [AddCommGroup V] {D : Old V} {P : Set (I → V)}
  {κ : Cardinal.{0}} {S : ScalarMeets.Space V κ} {H : Ambient S}
  {K : V →+ V} {i : I} {s : Finset I} {x : I → V}

theorem lift_sum (w : s → I → V)
    (hw : ∀ j : s, w j ∈ zeros P (s.erase j.val) ∧ w j j.val = x j.val)
    {l : I} (hl : l ∈ s) : (∑ j, w j) l = x l := by
  rw [Finset.sum_apply,Finset.sum_eq_single (⟨l,hl⟩ : s)]
  · exact (hw ⟨l,hl⟩).2
  · intro j _ hj
    exact (hw j).1.2 _ (Finset.mem_erase.mpr
      ⟨fun e => hj (Subtype.ext e.symm),hl⟩)
  exact fun hn => (hn (Finset.mem_univ _)).elim

theorem central_row [Fintype I]
    (hd : InAmbient H D) (split : Events D) (hp : D.has P)
    (inv : ColumnInvariant.Invariant D P) (k : Retract D (output P s i) K) (c : Central D K)
    (hx : x ∈ P) (lifts : ∀ j : s, x j.val ∈ output P (s.erase j.val) j.val) :
    ∃ M : s → V →+ V, (∀ j, Central D (M j)) ∧
      minus K (x i) = ∑ j : s, M j (x j.val) := by
  have r (j : s) : ∃ w ∈ zeros P (s.erase j.val), w j.val = x j.val := lifts j
  choose w hw using r
  choose M hm e using component hd split hp inv k c
  have hsum := ColumnInvariant.sum_mem (hd hp) w (fun j => (hw j).1.1)
  have y : (x-∑ j, w j) i ∈ output P s i :=
    ⟨_,⟨H.diff (hd hp) hx hsum,fun l hl => sub_eq_zero.mpr (lift_sum w hw hl).symm⟩,rfl⟩
  have z : minus K ((x-∑ j, w j) i) = 0 := sub_eq_zero.mpr (k.fixes _ y).symm
  rw [Pi.sub_apply,Finset.sum_apply,map_sub,map_sum,sub_eq_zero] at z
  refine ⟨M,hm,z.trans (Finset.sum_congr rfl ?_)⟩
  intro j _
  exact (e j _ _ ⟨w j,(hw j).1,(hw j).2,rfl⟩).symm

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.lift_sum
#print axioms Graviterra.CentralPartition.central_row
