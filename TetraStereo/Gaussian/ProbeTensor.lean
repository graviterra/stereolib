import TetraStereo.Gaussian.ProbeSlot
import TetraStereo.Gaussian.ProbeSplit
import TetraStereo.Gaussian.ShearFrames

/-!
# Graviterra — the two maps defining the actual Gaussian probe

All maps are lifted from endomorphisms at the original depths and
slot counts. The interchange swaps the halves of the outermost slot.
The transfer first projects, then exchanges, then acts by the
tensor cubing map on the second half.
-/

noncomputable section
namespace Graviterra.Probe

open Shear Hat Function

section
variable {V : Type} [AddCommGroup V] {p j d u : AddMonoid.End V}

structure Pairing (p j d u : AddMonoid.End V) : Prop where
  pp : p * p = p
  jj : j * j = 1
  pd : p * d = d * p
  pu : p * u = u * p
  ju : j * u = u * j
  pj : p * j + j * p = j

theorem Pairing.split (s : Pairing p j d u) (hd : Bijective d) :
    Split p (d * j * p) := by
  have e : Involutive j := fun x => DFunLike.congr_fun s.jj x
  have h : Bijective (d * j) := hd.comp e.bijective
  apply of_swap s.pp h
  rw [← mul_assoc,s.pd,mul_assoc,mul_assoc,← mul_add,s.pj]

theorem Pairing.shear (s : Pairing p j d u) (hd : d * u = u ^ 3 * d) :
    d * j * p * u = u ^ 3 * (d * j * p) := by
  rw [mul_assoc,s.pu,← mul_assoc _ u,mul_assoc d j u,s.ju,← mul_assoc d u j,hd]
  simp only [mul_assoc]

theorem Pairing.lift (S : System) (a b c v : Operators S)
    (s : ∀ n, Pairing (a n) (b n) (c n) (v n)) :
    Pairing (liftEnd S a) (liftEnd S b) (liftEnd S c) (liftEnd S v) ∧
      liftEnd S (c * b * a) = liftEnd S c * liftEnd S b * liftEnd S a := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_⟩
  · rw [← map_mul]
    exact congrArg (liftEnd S) (funext fun n => (s n).pp)
  · rw [← map_mul,← map_one (liftEnd S)]
    exact congrArg (liftEnd S) (funext fun n => (s n).jj)
  · rw [← map_mul,← map_mul]
    exact congrArg (liftEnd S) (funext fun n => (s n).pd)
  · rw [← map_mul,← map_mul]
    exact congrArg (liftEnd S) (funext fun n => (s n).pu)
  · rw [← map_mul,← map_mul]
    exact congrArg (liftEnd S) (funext fun n => (s n).ju)
  · rw [← map_mul,← map_mul,← map_add]
    exact congrArg (liftEnd S) (funext fun n => (s n).pj)
  rw [map_mul,map_mul]

theorem Pairing.frames (s : Pairing p j d u) (I : Type) :
    Pairing (repeatFrame I p) (repeatFrame I j) (repeatFrame I d) (repeatFrame I u) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [← map_mul,s.pp]
  · rw [← map_mul,s.jj,map_one]
  · rw [← map_mul,← map_mul,s.pd]
  · rw [← map_mul,← map_mul,s.pu]
  · rw [← map_mul,← map_mul,s.ju]
  rw [← map_mul,← map_mul,← map_add,s.pj]

end

variable (I : Type) [Fintype I] [Nonempty I] (u : Ultrafilter ℕ)
  (hu : (u : Filter ℕ) ≤ Filter.atTop)

def projectStage : Operators (gaussian I u hu) :=
  fun n => repeatFrame I (left (depth n) (slots n))

def exchangeStage : Operators (gaussian I u hu) :=
  fun n => repeatFrame I (swap (depth n) (slots n))

def transferStage : Operators (gaussian I u hu) :=
  stageCube I u hu * exchangeStage I u hu * projectStage I u hu

def project := liftEnd (gaussian I u hu) (projectStage I u hu)
def flip := liftEnd (gaussian I u hu) (exchangeStage I u hu)
def transfer := liftEnd (gaussian I u hu) (transferStage I u hu)

theorem pairing :
    Pairing (project I u hu) (flip I u hu) (cuber I u hu) (shear I u hu) ∧
    transfer I u hu = cuber I u hu * flip I u hu * project I u hu := by
  apply Pairing.lift (gaussian I u hu) (projectStage I u hu) (exchangeStage I u hu)
    (stageCube I u hu) (stageShear I u hu)
  intro n
  have h : 0 < slots n := Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos n) 4)
  exact Pairing.frames (V := Core n) (p := left (depth n) (slots n))
    (j := swap (depth n) (slots n)) (d := L (depth n) (slots n)) (u := U (depth n) (slots n))
    ⟨left_left _ _,swap_swap _ _,left_L _ _,left_U _ _,swap_U _ _,left_swap _ _ h⟩ I

theorem project_shear :
    project I u hu * shear I u hu = shear I u hu * project I u hu := (pairing I u hu).1.pu

theorem tensor_split : Split (project I u hu) (transfer I u hu) := by
  rw [(pairing I u hu).2]
  exact (pairing I u hu).1.split (cuber_bijective I u hu)

theorem transfer_shear :
    transfer I u hu * shear I u hu = (shear I u hu)^3 * transfer I u hu := by
  rw [(pairing I u hu).2]
  exact (pairing I u hu).1.shear (cuber_shear I u hu)

#print axioms Pairing.lift
#print axioms pairing
#print axioms project_shear
#print axioms tensor_split
#print axioms transfer_shear

end Graviterra.Probe
