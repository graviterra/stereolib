import TetraStereo.Combinatorics.UniversalDesignTolerance
import TetraStereo.Combinatorics.UniversalNoiseMeter

/-! # Full arithmetic meter for the first impossible manufacturing tolerance -/
namespace TetraStereo.Combinatorics.Universal.Design.Tolerance
open HexagonCage.Runtime Work Energy.Scale Choice.Rate Noise
variable {P X W : Type} [DecidableEq P] [DecidableEq X] (ps : List P) (g : Formula P)

def failureM :=
  ((((renameFM Sum.inl g).both
    (foldM .top Formula.and (fun i => unitOp
      (within (.sub (.var (.inl i)) (.var (.inr (.inl i)))) (.var (.inr (.inr ()))))) ps)
    (fun f b => f.not.and b)).next (someFM ps (.inr ()))).localOp Formula.not).next
    (fun h => (someFM ps () h).localOp (fun f => Formula.and (.le 0 (.var ())) f.not))

def failureCost :=
  (formulaNodes g + cells ps (fun _ => 1) + 1 + someCost ps (wrong ps g) + 1 + 1) +
    (someCost ps (centers ps g) + 1) + 1

theorem failure_spec : (failureM ps g).out = failure ps g ∧
    (failureM ps g).steps = failureCost ps g := by
  simp only [failureM,Meter.next,Meter.localOp,Meter.both,renameFM_out,renameFM_steps,
    foldM_out,foldM_steps,unitOp,someFM_out,someFM_steps,failureCost,wrong,centers,
    failure,Formula.all,and_self]

variable (xs : List X) (ws : List W) (F : Family X P W) (D : Formula P) (T : Table W)

def compute := ((regionM xs ps ws F D T).next (failureM ps)).next annotateM

def computeCost :=
  let a := region xs ps ws F D T
  price xs ps ws F + failureCost ps a + 1 + annotateCost (failure ps a) + 1

theorem compute_spec (hx : ∀ i, i ∈ xs) (hp : ∀ i, i ∈ ps) (hw : ∀ i, i ∈ ws) :
    let m := compute ps xs ws F D T
    Answer {r | Failed (fits F D T) r} m.out.1 m.out.2 ∧
      m.steps = computeCost ps xs ws F D T := by
  obtain ⟨a,b⟩ := region_spec xs ps ws F D T
  obtain ⟨c,d⟩ := failure_spec ps (region xs ps ws F D T)
  simp only [compute,Meter.next,a,b,c,d,annotateM_out,annotateM_steps,computeCost,and_true]
  exact inverse hp hx hw F D T

assert_kernel_only failure_spec
assert_kernel_only compute_spec
end TetraStereo.Combinatorics.Universal.Design.Tolerance
