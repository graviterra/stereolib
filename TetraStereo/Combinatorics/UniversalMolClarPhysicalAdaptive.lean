import TetraStereo.Combinatorics.UniversalMolClarPhysicalEquator

/-! # Genuine finite measurements with conditional settings

The spectator label uses zero padding at the two free sites.
These labels and the final pair outcomes index a physical POVM
on the whole system. Its distance includes the spectator result.
-/
namespace TetraStereo.Clar.Physical.Probe
open Finset Quantum Inertia
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section

variable {I : Type*} [DecidableEq I] {i j : Sites I}

abbrev Labels (i j : Sites I) := {z : Bits I // z i = false ∧ z j = false}

def pad (h : i ≠ j) (x : Bits I) : Labels i j :=
  ⟨put i j x false false,by simp [put,h]⟩

theorem pad_fixed (h : i ≠ j) (x : Bits I) : fixed i j (pad h x).val x :=
  fun _ p q => (fixed_put i j x false false _ p q).symm

theorem pad_eq (h : i ≠ j) (z : Labels i j) (x : Bits I) :
    fixed i j z.val x ↔ z = pad h x := by
  refine ⟨fun t => ?_,fun k => k.symm ▸ pad_fixed h x⟩
  apply Subtype.ext
  change z.val = put i j x false false
  rw [←fixed_put_eq t]
  simpa only [z.property.1,z.property.2] using (put_labels h z.val).symm

def assemble (h : i ≠ j) : Labels i j × Two ≃ Bits I where
  toFun p := embed i j p.1.val p.2
  invFun x := (pad h x,localBits i j x)
  left_inv _ := Prod.ext ((pad_eq h _ _).mp (fixed_put _ _ _ _ _)).symm (local_embed h _ _)
  right_inv x := embed_local h (pad_fixed h x)

theorem on_slice (h : i ≠ j) (z : Labels i j) (x y : Bits I) :
    slice i j z.val eye x y = if z = pad h x then eye x y else 0 := by
  rw [slice]
  by_cases u : fixed i j z.val x
  · rw [if_pos ((pad_eq h _ _).mp u)]
    by_cases v : fixed i j z.val y
    · have g : localBits i j x = localBits i j y ↔ x = y :=
        ⟨fun k => (embed_local h u).symm.trans
          ((congrArg (embed i j z.val) k).trans (embed_local h v)),congrArg _⟩
      simp only [u,v,true_and,if_true,eye,g]
    · have n : x ≠ y := fun t => v (t ▸ u)
      simp [v,eye,n]
  simp [u,(pad_eq h z x).not.mp u]

variable {T : Type*} [Fintype T] [Fintype I] {M : Labels i j → T → PairOp}

def outcome (M : Labels i j → T → PairOp) (o : Labels i j × T) :=
  slice i j o.1.val (M o.1 o.2)

theorem outcome_pos (k : ∀ z, POVM (M z)) (o : Labels i j × T) :
    (Matrix.of (outcome M o)).PosSemidef := by
  obtain ⟨A,d⟩ := Spectral.positive_factor ((k o.1).1 o.2)
  let B := fun x : Bits I => if fixed i j o.1.val x then A (localBits i j x) else 0
  have e : Matrix.of (outcome M o) = Spectral.density B := by
    ext x y
    have g : M o.1 o.2 (localBits i j x) (localBits i j y) =
        gram A (localBits i j y) (localBits i j x) :=
      congrArg (fun W : Matrix Two Two ℂ => W (localBits i j x) (localBits i j y)) d
    by_cases u : fixed i j o.1.val x <;> by_cases v : fixed i j o.1.val y <;>
      simp [outcome,slice,g,Spectral.density_apply,B,u,v,gram]
  rw [e]
  exact Spectral.density_pos B

theorem outcome_complete (h : i ≠ j) (k : ∀ z, POVM (M z)) :
    ∑ o, outcome M o = eye := by
  funext x y
  have u (z : Labels i j) : ∑ t, outcome M (z,t) x y = slice i j z.val eye x y := by
    have e := congrFun (congrFun (k z).2 (localBits i j x)) (localBits i j y)
    simp only [sum_apply] at e
    simp only [outcome,slice]
    by_cases n : fixed i j z.val x ∧ fixed i j z.val y
    · simp only [if_pos n,e]
    simp only [if_neg n,sum_const_zero]
  simp only [sum_apply,Fintype.sum_prod_type,u,on_slice h]
  rw [sum_eq_single (pad h x)]
  · exact if_pos rfl
  · exact fun _ _ n => if_neg n
  exact fun n => False.elim (n (mem_univ _))

variable {r s : ℕ} {A : Ens (Bits I) r} {B : Ens (Bits I) s}

def total (A : Ens (Bits I) r) (B : Ens (Bits I) s) (M : Labels i j → T → PairOp) :=
  (∑ o, ‖contrast A B (outcome M o)‖) / 2

theorem total_eq (A : Ens (Bits I) r) (B : Ens (Bits I) s) (M : Labels i j → T → PairOp) :
    total A B M = ∑ z, distance A B i j z.val (M z) := by
  simp only [total,Fintype.sum_prod_type,outcome,distance,sum_div]

assert_kernel_only assemble
assert_kernel_only outcome_pos
assert_kernel_only outcome_complete
assert_kernel_only total_eq
end
end TetraStereo.Clar.Physical.Probe
