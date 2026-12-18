import TetraStereo.Combinatorics.UniversalMolClarPhysicalSection

/-! # Zero magnetization leaves just the 01,10 interference term

No purity classification is assumed. The section identity needs
only equal diagonals and support at zero total magnetization.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Product Function
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {i j : Sites I}

def exterior (i j : Sites I) (z : Bits I) :=
  ∑ k ∈ (univ.erase i).erase j, Support.parity (z k)

theorem magnet_put (h : i ≠ j) (z : Bits I) (u v : Bool) :
    Support.magnet (put i j z u v) =
      Support.parity u + (Support.parity v + exterior i j z) := by
  have m : j ∈ univ.erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have p : put i j z u v i = u := by rw [put,update_of_ne h,update_self]
  have q : put i j z u v j = v := by rw [put,update_self]
  rw [Support.magnet,←add_sum_erase _ _ (mem_univ i),←add_sum_erase _ _ m,p,q]
  refine congrArg (Support.parity u + ·) (congrArg (Support.parity v + ·) ?_)
  exact sum_congr rfl fun k hk => congrArg Support.parity
    (fixed_put _ _ _ _ _ _ (mem_erase.mp (mem_erase.mp hk).2).1 (mem_erase.mp hk).1)

def Balanced (v : Bits I → ℂ) := ∀ x, Support.magnet x ≠ 0 → v x = 0

theorem balanced {E : I → I → Prop} {v : Bits I → ℂ}
    (h : Support.Drawn E (vector v)) : Balanced v :=
  fun x m => Classical.byContradiction fun n =>
    m ((Support.member_support (Support.drawn_iff.mp h 0) x n).balanced)

theorem sections (h : i ≠ j) (z : Bits I) :
    (∀ v : Bits I → ℂ, Balanced v → v (put i j z false false) = 0 ∧ v (put i j z true true) = 0) ∨
    (∀ v : Bits I → ℂ, Balanced v → v (put i j z false true) = 0 ∧ v (put i j z true false) = 0 ∧
      v (put i j z false false) = 0) ∨
    (∀ v : Bits I → ℂ, Balanced v → v (put i j z false true) = 0 ∧ v (put i j z true false) = 0 ∧
      v (put i j z true true) = 0) := by
  by_cases m : exterior i j z = 0
  · left
    intro v b
    exact ⟨b _ (by rw [magnet_put h,m];norm_num [Support.parity]),
      b _ (by rw [magnet_put h,m];norm_num [Support.parity])⟩
  right
  have g (v : Bits I → ℂ) (b : Balanced v) :
      v (put i j z false true) = 0 ∧ v (put i j z true false) = 0 :=
    ⟨b _ (by rw [magnet_put h];simpa [Support.parity] using m),
     b _ (by rw [magnet_put h];simpa [Support.parity] using m)⟩
  by_cases a : Support.magnet (put i j z false false) = 0
  · right
    intro v b
    refine ⟨(g v b).1,(g v b).2, b _ ?_⟩
    rw [magnet_put h] at a ⊢
    norm_num [Support.parity] at a ⊢
    intro e
    have k : (4:ℂ) = 0 := by linear_combination a-e
    norm_num at k
  exact .inl fun v b => ⟨(g v b).1,(g v b).2,b _ a⟩

assert_kernel_only magnet_put
assert_kernel_only balanced
assert_kernel_only sections
end
end TetraStereo.Clar.Physical
