import TetraStereo.Combinatorics.UniversalMolClarBudgetX
import TetraStereo.Combinatorics.UniversalMolClarWitness38

/-! # An optimal two-site amendment of the 38-site Z table

R3 and L4 refer to zero-based indices in the supplied adjacency lists.
Every other outcome is fixed at the positive stored Z bit.
-/
namespace TetraStereo.Clar
open Finset Columns MvPolynomial Stripe
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop}
  {d e : Double E} {f g : Poly (Sites I)} {n : ℕ}

def Stripe.Budget (E : I → I → Prop) (n : ℕ) :=
  ∀ f g, PhysicalData E f → PhysicalData E g → Through n f g → f = g

theorem SingleLoss.budget (c : Chart E) (loss : SingleLoss d e) :
    Budget E n ↔ 2 ≤ n := by
  constructor
  · intro b
    by_contra! k
    have z : ZComplete E :=
      fun _ _ hf hg u => b _ _ hf hg fun w hw =>
        (one_iff hf hg).mpr u w (hw.trans (by omega))
    exact Stripe.collision c loss.ne loss.same
      (Ear.coincide_iff.mpr (Ear.transfer_of_rank ((mixed_transfer c).mp z)))
  · intro k f g hf hg h
    obtain ⟨w,cost,r⟩ := loss.sufficient
    have cheap : Through 1 f g := fun x hx => h x (hx.trans (by omega))
    exact r f g hf hg ((one_iff hf hg).mp cheap) (h w (cost ▸ k))

namespace Patch38

theorem extra :
    eval (edgePoint (3:Idx) 4) (column (duo p q)) -
      eval (edgePoint (3:Idx) 4) (column (duo r s)) = 1/16 := by
  rw [←factor p.val q.val (duo p q) rfl,←factor r.val s.val (duo r s) rfl]
  simp only [map_mul,edge_dimer,edgeFactor]
  rw [if_pos (by decide +kernel),if_neg (by decide +kernel),if_neg (by decide +kernel),
    if_neg (by decide +kernel)]
  norm_num

theorem repair {f g : Form} (hf : PhysicalData G.edge f) (hg : PhysicalData G.edge g)
    (h : ∀ z, Stripe.sample (pt z) f = Stripe.sample (pt z) g)
    (k : (edgeEvent (3:Idx) 4).probability f = (edgeEvent (3:Idx) 4).probability g) :
    f = g := by
  refine loss.recover ?_ hf hg h k
  apply sub_ne_zero.mp
  rw [extra];norm_num

theorem optimal : Budget G.edge n ↔ 2 ≤ n := loss.budget chart

theorem separates :
    eval (edgePoint (3:Idx) 4) (normSq ψ) - eval (edgePoint (3:Idx) 4) (normSq φ) = 1/16 := by
  rw [←map_sub,discrepancy,map_sub,extra]

assert_kernel_only repair
assert_kernel_only optimal
assert_kernel_only separates
end Patch38
end
end TetraStereo.Clar
