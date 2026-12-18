import TetraStereo.Combinatorics.UniversalMolClarSixRows

/-! # Small certificates for signed spectator rows

Each pair of doubled drawings is checked against the whole Z
table by the orbit test. For the new rows, a packed spanning
forest verifies the component labels and an integer bitmap
records which lists have even parity in every component.
-/
namespace TetraStereo.Clar.Six
open Finset Packed Columns Matching
open scoped Classical
noncomputable section

structure Side where
  p : Record
  q : Record
  f : Forest
  mask : ℕ

structure Collision where
  left : Side
  right : Side
  count : ℕ

def bit (b i : ℕ) : ℤ := if b.testBit i then 1 else 0

def difference (a : Collision) (i : ℕ) := bit a.left.mask i - bit a.right.mask i

variable {n m : ℕ} {g : Patch (Slots n)} {H : Holes (n+1)}
  {T : Fin m → List (Sites (Slots n))}

def verify (g : Patch (Slots n)) (H : Holes (n+1))
    (T : Fin m → List (Sites (Slots n))) (k : ℕ) (a : Side) :=
  legal g 5 a.p && legal g 5 a.q &&
    verifyTree H (row n 5 a.p) (row n 5 a.q) a.f &&
    blocks (leader (n := n) a.f) == k &&
    (List.finRange m).all fun i =>
      indicator (part H (row n 5 a.p) a.f) (T i) == a.mask.testBit i.val

def verifyPair (g : Patch (Slots n)) (H : Holes (n+1))
    (T : Fin m → List (Sites (Slots n))) (a : Collision) :=
  verify g H T a.count a.left && verify g H T a.count a.right &&
    agreeZ n 5 a.left.p a.left.q a.right.p a.right.q

theorem verify_legal {k : ℕ} {a : Side} (h : verify g H T k a = true) :
    legal g 5 a.p = true ∧ legal g 5 a.q = true := by
  simp only [verify,Bool.and_eq_true] at h
  exact h.1.1.1

theorem side_read {k : ℕ} {a : Side} (two : zeros H = 2) (h : verify g H T k a = true)
    {P Q : Drawing g.edge} (p : (P.val : Route n) = row n 5 a.p)
    (q : (Q.val : Route n) = row n 5 a.q) (i : Fin m) :
    testRow H (T i) (column (duo P Q)) = (2:ℂ)^k * (bit a.mask i.val : ℂ) := by
  simp only [verify,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_finRange,true_implies] at h
  have u : Groups H P.val Q.val a.f := by rw [p,q];exact tree_ok h.1.1.2
  rw [column_read P Q two u,p,h.1.2,h.2 i,bit]
  split <;> simp

theorem collision_read {a : Collision} (two : zeros H = 2) (h : verifyPair g H T a = true) :
    ∃ d e : Double g.edge, entry d = entry e ∧ ∀ i,
      testRow H (T i) (column d) - testRow H (T i) (column e) =
        (2:ℂ)^a.count * (difference a i.val : ℂ) := by
  simp only [verifyPair,Bool.and_eq_true] at h
  obtain ⟨ha,hb⟩ := verify_legal h.1.1
  obtain ⟨hc,hd⟩ := verify_legal h.1.2
  obtain ⟨P,p⟩ := valid ha
  obtain ⟨Q,q⟩ := valid hb
  obtain ⟨R,r⟩ := valid hc
  obtain ⟨S,s⟩ := valid hd
  refine ⟨duo P Q,duo R S,same_entry ha hc p q r s h.2,?_⟩
  intro i
  rw [side_read two h.1.1 p q,side_read two h.1.2 r s,difference,Int.cast_sub,mul_sub]

assert_kernel_only collision_read
end
end TetraStereo.Clar.Six
