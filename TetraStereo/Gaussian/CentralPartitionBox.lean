import TetraStereo.Gaussian.CentralPartition
import TetraStereo.Gaussian.CentralPartitionAgreement

/-!
# Graviterra — full products of an old unary domain

The cost of every such product is zero for a preserving operator.
Any old relation containing the product has a last fibre at least
as large as its unary domain. These claims do not require invariance
under all old graph maps.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarIteration
variable {S : Hat.System} {D : Old (Space S)} {X : Space S →+ Space S}
  {A : Set (Space S)} {n : ℕ} {P : Set (Index n Unit → Space S)}

def slab (A : Set (Space S)) (n : ℕ) := {v : Index n Unit → Space S | ∀ i, v i ∈ A}

theorem slab_old (a : Unary D A) (n : ℕ) : D.has (slab A n) :=
  D.all (fun i => {v : Index n Unit → Space S | v i ∈ A})
    (fun i => D.pull (fun _ : Unit => i) a)

theorem slab_inv (a : Fixed D A) (n : ℕ) : ColumnInvariant.Invariant D (slab A n) :=
  fun T t v h i => a T t (v i) (h i)

variable (hd : InAmbient (ambient S) D) (a : Unary D A)
include hd a

theorem slab_rank (n : ℕ) :
    rank (slab A n) = ((n:ℝ)+1) * (ranked S).G.r A := by
  have p := (ranked S).G.product (fun _ : Index n Unit => A) (fun _ => a.label hd)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Index,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_unit,mul_one,Nat.cast_succ] at p
  exact p

theorem slab_fibre (hp : D.has P) (inc : slab A n ⊆ P) :
    (ranked S).G.r A ≤ rank (fibre P) := by
  have u : Unary (ambient S).alg A := hd a
  rw [← node_rank (ranks S) u,terminal_rank (hd hp)]
  apply mono (ranks S) u
    (image_has (select_has (ambient S).alg last) (fibre_has (hd hp)))
  intro y hy
  let v := ColumnInvariant.axis (Fin.last n,()) (y ())
  refine ⟨v,⟨inc ?_,?_⟩,?_⟩
  · intro i
    change ColumnInvariant.axis (Fin.last n,()) (y ()) i ∈ A
    rw [ColumnInvariant.axis_apply]
    split
    · exact hy
    exact a.zero hd
  · funext i
    change ColumnInvariant.axis (Fin.last n,()) (y ()) (i.1.castSucc,i.2) = 0
    rw [ColumnInvariant.axis_apply,if_neg (fun e => Fin.castSucc_ne_last i.1 (congrArg Prod.fst e))]
  funext i
  change ColumnInvariant.axis (Fin.last n,()) (y ()) (Fin.last n,i) = y i
  simp [ColumnInvariant.axis_apply]

theorem slab_cost (hx : (ambient S).alg.has (ScalarTerms.graph X)) (keep : Preserves D X)
    (n : ℕ) : ColumnMinimum.cost X (slab A n) = 0 := by
  have p := hd (slab_old a n)
  have e : rank (list X (slab A n)) = rank (select first '' list X (slab A n)) := by
    apply select_rank (ranks S) (labeled hx p)
    intro v hv z
    rw [← as_column hv,z]
    funext i
    exact iterate_fixed X.map_zero _
  have w : select first '' list X (slab A n) = node A := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact hv.1 (0,())
    intro hy
    have all (m : ℕ) : X^[m] (y ()) ∈ A := by
      induction m with
      | zero => exact hy
      | succ m ih =>
        rw [iterate_succ_apply']
        exact keep a (fun _ : Unit => X^[m] (y ())) ih
    exact ⟨ScalarIteration.column X y n,⟨fun i => all i.1.val,
      (res_zero ..).mpr (fun i => iterate_succ_apply' X i.1.val _)⟩,rfl⟩
  have s : rank (node A) = (ranked S).G.r A :=
    node_rank (ranks S) (show Unary (ambient S).alg A from hd a)
  rw [ColumnMinimum.cost,slab_rank hd a,e,w,s,sub_self]

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.slab_rank
#print axioms Graviterra.CentralPartition.slab_fibre
#print axioms Graviterra.CentralPartition.slab_cost
