import TetraStereo.Combinatorics.UniversalMolClarRegister

/-! # Combining triangular witnesses from rectangular batches -/
namespace TetraStereo.Clar.Packed
open Matching Columns Finset
open scoped Classical
section
variable {n : ℕ} {g : Patch (Fin (n+1))} {w : Tests (n+1)}
  {a b : ℕ} {u v : List Record} {k : ℕ}

def Reached (g : Patch (Fin (n+1))) (w : Tests (n+1)) (a : ℕ) :=
  ∀ i, a.testBit i = true →
    ∃ d : Double g.edge, compatible d (outcome w i) ∧ ∀ j < i, ¬ compatible d (outcome w j)

theorem Reached.join (ha : Reached g w a) (hb : Reached g w b) : Reached g w (a ||| b) := by
  intro i h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha i) (hb i)

theorem Reached.done (ha : Reached g w a) (full : a = 2^w.width-1) :
    Stair g.edge w.width (outcome w) := by
  intro i h
  apply ha
  rw [full,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true h

theorem Reached.batch (hu : u.all (legal g k) = true) (hv : v.all (legal g k) = true)
    (h : leaders (registered w k u) (registered w k v) = a) : Reached g w a := by
  intro i e
  rw [←h] at e
  simp only [leaders,union_spec] at e
  obtain ⟨x,hx,y,hy,q⟩ := e
  have mx := register_subset hu hx
  have my := register_subset hv hy
  simp only [masks,List.mem_map,Search.mem_all] at mx my
  obtain ⟨_,⟨P,rfl⟩,rfl⟩ := mx
  obtain ⟨_,⟨Q,rfl⟩,rfl⟩ := my
  obtain ⟨d,z⟩ := realize w P.property Q.property
  obtain ⟨yes,no⟩ := first_spec q
  have r : (double w d).2 = mask w P.val &&& mask w Q.val := by rw [z];rfl
  rw [←r,bit] at yes
  refine ⟨d,yes.2,fun j l t => ?_⟩
  have m := (bit w d j).mpr ⟨l.trans yes.1,t⟩
  rw [r,no _ l] at m
  contradiction

assert_kernel_only Reached.batch
assert_kernel_only Reached.done
end
end TetraStereo.Clar.Packed
