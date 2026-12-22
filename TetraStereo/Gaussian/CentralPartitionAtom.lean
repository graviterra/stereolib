import TetraStereo.Gaussian.CentralPartitionContinuation
import TetraStereo.Gaussian.CentralPartitionJump

/-!
# Graviterra — an atom forced by the final fibre

At order d of a visible scalar recurrence, take any maximizing old
relation of length d. Its last fibre has rank at most the mass of the
actual real degree law at d. The relation need not be invariant.
-/

noncomputable section
namespace Graviterra.CentralPartition
open Function Set Hat ScalarTerms ScalarTable ScalarIteration ScalarChain ScalarIteration.History
variable {S : Hat.System} [Module ℚ (Space S)] {D : Old (Space S)}
  {E : Type} [Field E] {B : Subfield E} {c : E} {n : ℕ}
  {f : E →+* AddMonoid.End (Space S)}
  {P : Set (Index n Unit → Space S)} {b : Fin (n+1) → B}
  (hd : InAmbient (ambient S) D) (cl : ScalarGenerated.Closed (ambient S) D)
  (lin : WithLinear D ℚ) (hc : (ambient S).alg.has (ScalarTerms.graph (f c)))
  (keep : Preserves D (f c)) (hp : D.has P)
  (e : gain (f c) P = potential D (f c) n)
include hd cl lin hc keep hp e

theorem before_degree (y : ℝ) (lo : (n:ℝ)+1-1 ≤ y) (hi : y < (n:ℝ)+1) :
    curve D (f c) ((n:ℝ)+1) - curve D (f c) y ≤
      ((n:ℝ)+1-y) * (rank (list (f c) P) - rank (fibre P)) := by
  cases n with
  | zero =>
    have u : (0:ℝ)+1-y ≥ 0 := by simpa using (sub_nonneg.mpr hi.le)
    have r : rank (list (f c) P) = rank P := by
      have z : list (f c) P = P := by
        ext v
        exact ⟨fun h => h.1,fun h => ⟨h,(res_zero ..).mpr (fun i => Fin.elim0 i.1)⟩⟩
      rw [z]
    have a : rank (fibre P) ≤ rank P :=
      mono (ranks S) (fibre_has (hd hp)) (hd hp) (fun _ h => h.1)
    rw [Nat.cast_zero,vanish hd cl keep (0+1) (by norm_num),vanish hd cl keep y
      (by simpa using hi.le),sub_self,r]
    exact mul_nonneg u (sub_nonneg.mpr a)
  | succ n =>
    rw [integer hd cl hc keep lin,← e]
    rw [Nat.cast_succ] at lo hi ⊢
    let t := y - ((n:ℝ)+1)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨by unfold t; linarith only [lo],by unfold t; linarith only [hi]⟩
    have a := test_le hd cl hc keep ht hp
    rw [show (n:ℝ)+1+t = y by unfold t; ring,profit,charge_eq t (hd hp)] at a
    have m : rank P = rank (select prev '' P) + rank (fibre P) :=
      nullity (ranks S) (select_has (ambient S).alg prev) (hd hp)
    rw [gain,Nat.cast_succ,m]
    unfold t at a
    linarith only [a]

theorem recurrence_atom (named : ∀ a : B, D.has (ScalarTerms.graph (f a.val)))
    (r : Recurs B c b) :
    rank (fibre P) ≤ (law D (f c) hd cl keep).real {(n:ℝ)+1} := by
  have old : D.has (prolong f b P) :=
    restrict_has prev (equation_old (coeffMaps f b) lin (fun i => named (b i))) hp
  have a := prolong_rank hd hc hp old r
  have rr : ∀ y : ℝ, (n:ℝ)+1 < y → y ≤ (n:ℝ)+1+1 →
      (y-((n:ℝ)+1)) * rank (list (f c) P) ≤
        curve D (f c) y - curve D (f c) ((n:ℝ)+1) := by
    intro y lo hi
    let t := y - ((n:ℝ)+1)
    have ht : t ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr lo.le,by unfold t; linarith only [hi]⟩
    have z := test_le hd cl hc keep ht old
    rw [profit,show (n:ℝ)+1+t = y by unfold t; ring] at z
    rw [integer hd cl hc keep lin,← e,gain]
    have l : 0 ≤ y := le_trans (by positivity) lo.le
    linarith only [z,prolong_charge hd hp old ht,mul_le_mul_of_nonneg_left a l]
  have j := jump (real_law hd cl keep) (before_degree hd cl lin hc keep hp e) rr
  rwa [sub_sub_cancel] at j

end Graviterra.CentralPartition

#print axioms Graviterra.CentralPartition.before_degree
#print axioms Graviterra.CentralPartition.recurrence_atom
