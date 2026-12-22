import TetraStereo.Gaussian.HatArithmeticFree
import TetraStereo.Gaussian.HatArithmeticLoss
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Graviterra — quantitative matrix lifting on a free dyadic stage

A relation of first-projection defect δ agrees, after scaling by a
power of two, with a matrix modulo an input error of size ≤ √δ. The
denominator kernel also has size ≤ √δ. All sizes are normalized logs.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic

variable {A : Type} [AddCommGroup A] {N : ℕ}

def first (P : AddSubgroup (Bool → A)) : P →+ A :=
  (Pi.evalAddMonoidHom (fun _ : Bool => A) false).comp P.subtype

def second (P : AddSubgroup (Bool → A)) : P →+ A :=
  (Pi.evalAddMonoidHom (fun _ : Bool => A) true).comp P.subtype

def defect (P : AddSubgroup (Bool → A)) : ℝ := 1 - size A (first P).range

def scale (A : Type) [AddCommGroup A] (j : ℕ) : AddMonoid.End A :=
  ((2^j : ℕ) : AddMonoid.End A)

lemma scale_apply (j : ℕ) (a : A) : scale A j a = (2^j : ℕ) • a := rfl

theorem Free.torsion (f : Free N A) (j : ℕ) :
    Nat.card (scale A j).ker ^ N ≤ Nat.card A ^ j := by
  classical
  obtain ⟨I,fi,⟨e⟩⟩ := f
  let U := Finset.univ.filter (fun a : RingAt N => (2^j : ℕ) • a = 0)
  have hc : Nat.card U ≤ 2^j := by
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact IsAddCyclic.card_nsmul_eq_zero_le (by positivity)
  let g : (scale A j).ker → I → U := fun a i => ⟨e a i,by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have he : (2^j : ℕ) • e a.val = 0 := by
      rw [← map_nsmul,show (2^j : ℕ) • a.val = 0 from a.property,map_zero]
    exact congrFun he i⟩
  have hg : Function.Injective g :=
    fun a b h => Subtype.ext (e.injective (funext fun i => congrArg Subtype.val (congrFun h i)))
  refine (Nat.pow_le_pow_left (Nat.card_le_card_of_injective g hg) N).trans ?_
  rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fun,Nat.card_zmod]
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hc _) _).trans_eq ?_
  rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul]
  congr 1
  ac_rfl

variable [Finite A] [Nontrivial A]

theorem Free.scale_size (f : Free N A) (j : ℕ) :
    (N:ℝ) * size A (scale A j).ker ≤ j := by
  have hc : Nat.card (Fin N → (scale A j).ker) ≤ Nat.card (Fin j → A) := by
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin]
    exact f.torsion j
  have h := size_le A hc
  rw [size_pi,size_power] at h
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using h

lemma defect_nonneg (P : AddSubgroup (Bool → A)) : 0 ≤ defect P :=
  sub_nonneg.mpr ((size_sub A (first P).range).trans_eq (size_self A))

theorem Free.relation (f : Free N A) (hN : 0 < N) (P : AddSubgroup (Bool → A)) :
    ∃ (j : ℕ) (H : AddSubgroup A) (g : A →+ P),
      (j:ℝ) ≤ N * Real.sqrt (defect P) ∧
      size A (scale A j).ker ≤ Real.sqrt (defect P) ∧
      size A H ≤ Real.sqrt (defect P) ∧
      ∀ x, scale A j x - (g x).val false ∈ H := by
  let d := Real.sqrt (defect P)
  let j := ⌊(N:ℝ) * d⌋₊
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hN' : 0 < (N:ℝ) := by exact_mod_cast hN
  have hj : (j:ℝ) ≤ N * d := Nat.floor_le (mul_nonneg hN'.le hd)
  have ht : (N:ℝ) * d < j + 1 := Nat.lt_floor_add_one _
  obtain ⟨H,hH,hs⟩ := correction f.killed j (first P).range
  have hH' : size A H ≤ d := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (j:ℝ) + 1)
    refine hH.trans ?_
    have e : defect P = d*d := (Real.mul_self_sqrt (defect_nonneg P)).symm
    change (N:ℝ) * defect P ≤ _
    rw [e,← mul_assoc]
    exact mul_le_mul_of_nonneg_right ht.le hd
  let p : P × H →+ A := (first P).comp (AddMonoidHom.fst P H) +
    H.subtype.comp (AddMonoidHom.snd P H)
  have hp (x : A) : ∃ y : P × H, p y = scale A j x := by
    obtain ⟨z,hz,hxz⟩ := hs x
    obtain ⟨w,hw⟩ := hxz
    refine ⟨(w,⟨_,H.nsmul_mem hz (2^j)⟩),?_⟩
    change first P w + (2^j : ℕ) • z = (2^j : ℕ) • x
    rw [hw,smul_sub,sub_add_cancel]
  have hk : Killed N (P × H) := by
    intro v
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (f.killed v.2.val))
    exact funext fun i => f.killed (v.1.val i)
  obtain ⟨r,hr⟩ := f.lift hk p (scale A j) hp
  refine ⟨j,H,(AddMonoidHom.fst P H).comp r,hj,
    le_of_mul_le_mul_left ((f.scale_size j).trans hj) hN',hH',fun x => ?_⟩
  rw [← hr]
  change (r x).1.val false + (r x).2.val - (r x).1.val false ∈ H
  rw [add_sub_cancel_left]
  exact (r x).2.property

#print axioms Free.torsion
#print axioms Free.scale_size
#print axioms Free.relation

end Graviterra.Hat.Arithmetic
