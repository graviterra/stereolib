import TetraStereo.Combinatorics.UniversalMolClarTwoRight

/-! # A triangular certificate in the directions missed by Z -/
namespace TetraStereo.Clar.Packed
open Matching Columns Finset MvPolynomial Stripe
open scoped Classical
section
variable {n : ℕ} {g : Patch (Fin (n+1))} {w : Tests (n+1)}
  {H : Holes (n+1)} {bits : ℕ}

structure Lift where
  a : Record
  b : Record
  c : Record
  d : Record

def liftBit (g : Patch (Fin (n+1))) (w : Tests (n+1))
    (H : Holes (n+1)) (bits : ℕ) (s : Lift) : ℕ :=
  if legal g bits s.a && legal g bits s.b && legal g bits s.c && legal g bits s.d &&
      agreeZ n bits s.a s.b s.c s.d then
    firstBit (live w H bits s.a s.b ^^^ live w H bits s.c s.d)
  else 0

def additions (w : Tests (n+1)) (H : Holes (n+1)) (k : Fin w.width) := mixed w H k.val

theorem lift_witness {s : Lift} (k : Fin w.width)
    (h : (liftBit g w H bits s).testBit k.val = true) :
    ∃ d e : Double g.edge, entry d = entry e ∧
      eval (additions w H k) (column d) ≠ eval (additions w H k) (column e) ∧
      ∀ j < k, eval (additions w H j) (column d) = eval (additions w H j) (column e) := by
  rw [liftBit] at h
  split at h
  next ok =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,ident⟩ := ok
    obtain ⟨P,p⟩ := valid ha
    obtain ⟨Q,q⟩ := valid hb
    obtain ⟨R,r⟩ := valid hc
    obtain ⟨S,u⟩ := valid hd
    obtain ⟨ne,off⟩ := first_spec h
    refine ⟨duo P Q,duo R S,same_entry ha hc p q r u ident,?_,?_⟩
    · rw [additions,test_pair p q H k.isLt,test_pair r u H k.isLt]
      rw [Nat.testBit_xor] at ne
      cases i : (live w H bits s.a s.b).testBit k.val <;>
        cases j : (live w H bits s.c s.d).testBit k.val <;> simp [i,j] at ne ⊢
      exact Ne.symm (by simp)
    · intro j l
      have v := off j.val l
      rw [Nat.testBit_xor] at v
      rw [additions,test_pair p q H j.isLt,test_pair r u H j.isLt]
      cases t : (live w H bits s.a s.b).testBit j.val <;>
        cases m : (live w H bits s.c s.d).testBit j.val <;> simp [t,m] at v ⊢
  simp at h

theorem lifted {s : List Lift} (all : unionMask (liftBit g w H bits) s = 2^w.width - 1) :
    Augment g.edge (additions w H) := by
  intro k
  have e : (unionMask (liftBit g w H bits) s).testBit k.val = true := by
    rw [all,Nat.testBit_two_pow_sub_one];exact decide_eq_true k.isLt
  obtain ⟨t,_,v⟩ := (union_spec _ _ _).mp e
  exact lift_witness k v

assert_kernel_only lifted
end
end TetraStereo.Clar.Packed
