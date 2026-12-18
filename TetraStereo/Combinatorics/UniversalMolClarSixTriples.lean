import TetraStereo.Combinatorics.UniversalMolClarSixTrades
import TetraStereo.Combinatorics.UniversalMolClarSixCross

/-! # Three copies of the same trade on induced subpatches

In each copy all three possibilities (u,u), (u,v), (v,v)
occur among the 39 collision columns. The mixed choice has
a transition between different auxiliary singlet products.
-/
namespace TetraStereo.Clar.Patch50.Triples
open Six Extension
noncomputable section
set_option maxRecDepth 6000

def leftA : Core ⊕ Rest ≃ Idx where
  toFun := Sum.elim ![15,9,4,21,16,10,5,0,22,17,11,6,1,18,12,7,2,13,8]
    ![19,20,3,14,24,23]
  invFun := ![.inl 7,.inl 12,.inl 16,.inr 2,.inl 2,.inl 6,.inl 11,.inl 15,
    .inl 18,.inl 1,.inl 5,.inl 10,.inl 14,.inl 17,.inr 3,.inl 0,
    .inl 4,.inl 9,.inl 13,.inr 0,.inr 1,.inl 3,.inl 8,.inr 5,.inr 4]
  left_inv := by unfold Function.LeftInverse;decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide +kernel

def rightA : Core ⊕ Rest ≃ Idx where
  toFun := Sum.elim ![12,7,19,13,8,3,20,14,9,4,0,21,15,10,5,1,16,11,6]
    ![18,2,17,22,23,24]
  invFun := ![.inl 10,.inl 15,.inr 1,.inl 5,.inl 9,.inl 14,.inl 18,.inl 1,
    .inl 4,.inl 8,.inl 13,.inl 17,.inl 0,.inl 3,.inl 7,.inl 12,
    .inl 16,.inr 2,.inr 0,.inl 2,.inl 6,.inl 11,.inr 3,.inr 4,.inr 5]
  left_inv := by unfold Function.LeftInverse;decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide +kernel

def leftB : Core ⊕ Rest ≃ Idx where
  toFun := Sum.elim ![17,21,24,7,11,16,20,23,2,6,10,15,19,1,5,9,14,0,4]
    ![12,13,3,8,22,18]
  invFun := ![.inl 17,.inl 13,.inl 8,.inr 2,.inl 18,.inl 14,.inl 9,.inl 3,
    .inr 3,.inl 15,.inl 10,.inl 4,.inr 0,.inr 1,.inl 16,.inl 11,
    .inl 5,.inl 0,.inr 5,.inl 12,.inl 6,.inl 1,.inr 4,.inl 7,.inl 2]
  left_inv := by unfold Function.LeftInverse;decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide +kernel

def rightB : Core ⊕ Rest ≃ Idx where
  toFun := Sum.elim ![20,24,10,14,19,23,5,9,13,18,22,1,4,8,12,17,0,3,7]
    ![11,2,6,15,16,21]
  invFun := ![.inl 16,.inl 11,.inr 1,.inl 17,.inl 12,.inl 6,.inr 2,.inl 18,
    .inl 13,.inl 7,.inl 2,.inr 0,.inl 14,.inl 8,.inl 3,.inr 3,
    .inr 4,.inl 15,.inl 9,.inl 4,.inl 0,.inr 5,.inl 10,.inl 5,.inl 1]
  left_inv := by unfold Function.LeftInverse;decide +kernel
  right_inv := by unfold Function.RightInverse Function.LeftInverse;decide +kernel

def embedding : Fin 3 → Inlay Core Rest Idx :=
  ![⟨leftA,rightA⟩,⟨leftB,rightB⟩,inclusion]

def aa : Fin 3 → Fin 39 := ![24,29,36]
def ab : Fin 3 → Fin 39 := ![25,30,37]
def bb : Fin 3 → Fin 39 := ![26,31,38]
def pick : Fin 3 → Fin 39 := ![0,5,24]

theorem induced : ∀ k i j,
    G.edge ((embedding k).right (.inl i)) ((embedding k).left (.inl j)) ↔ Patch38.G.edge i j := by
  unfold Patch.edge
  decide +kernel

theorem tables : ∀ k,
    Describes (witnesses (aa k)) ((embedding k).cross core u u) ∧
    Describes (witnesses (ab k)) ((embedding k).cross core u v) ∧
    Describes (witnesses (bb k)) ((embedding k).cross core v v) := by
  unfold Describes
  decide +kernel

theorem rows : ∀ k, (pick k).val < 30 ∧
    (witnesses (aa k)).count = 8 ∧ (witnesses (ab k)).count = 6 ∧
    (witnesses (bb k)).count = 8 ∧
    difference (witnesses (aa k)) (pick k).val ≠ 0 ∧
    difference (witnesses (aa k)) (pick k).val = difference (witnesses (ab k)) (pick k).val ∧
    difference (witnesses (aa k)) (pick k).val = difference (witnesses (bb k)) (pick k).val := by
  decide +kernel

theorem placements (k : Fin 3) :
    trade (aa k) = (embedding k).cross core u u ∧
    trade (ab k) = (embedding k).cross core u v ∧
    trade (bb k) = (embedding k).cross core v v := by
  obtain ⟨a,b,c⟩ := tables k
  exact ⟨(trade_matches _).unique a,(trade_matches _).unique b,(trade_matches _).unique c⟩

assert_kernel_only induced
assert_kernel_only rows
assert_kernel_only placements
end
end TetraStereo.Clar.Patch50.Triples
