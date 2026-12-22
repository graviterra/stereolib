import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.VecNotation

/-!
# Linear lower bounds for a transfer certificate

On an edge with prices A ≥ B, the two transfer inequalities certify
the smaller of 2B and (A+B)/2 per position at the tail.
-/
namespace Replication.GraphMargin.DelayCut

def Points (x r s : ℕ) : Prop := x ≤ r + s ∧ 2*x ≤ 3*r + s
def rate (A B : ℕ) : ℕ := if B ≤ A then min (2*B) ((A+B)/2) else 0

theorem pay {x r s : ℕ} (h : Points x r s) (A B : ℕ) :
    rate A B * x ≤ A*r + B*s := by
  obtain ⟨h₁,h₂⟩ := h
  by_cases e : B ≤ A
  · let k := rate A B
    have h3 : k ≤ 2*B ∧ 2*k ≤ A+B ∧ B ≤ k := by
      simp only [k,rate,if_pos e]
      omega
    change k * x ≤ _
    have p := Nat.mul_le_mul_left (2*B-k) h₁
    have q := Nat.mul_le_mul_left (k-B) h₂
    have u : (2*B-k) + 2*(k-B) = k := by omega
    have v : (2*B-k) + 3*(k-B) ≤ A := by omega
    have w : (2*B-k) + (k-B) = B := by omega
    calc
      _ = (2*B-k)*x + (k-B)*(2*x) := by rw [← mul_assoc, mul_comm (k-B) 2, ← add_mul,u]
      _ ≤ (2*B-k)*(r+s) + (k-B)*(3*r+s) := Nat.add_le_add p q
      _ = ((2*B-k)+3*(k-B))*r + ((2*B-k)+(k-B))*s := by ring
      _ ≤ _ := by rw [w]; exact Nat.add_le_add_right (Nat.mul_le_mul_right r v) _
  · simp [rate,e]

def Route (d : Fin 3) (a b u au ua bu ub : ℕ) : Prop :=
  (if d = 2 then Points u ua au else Points a au ua) ∧
  (if d = 0 then Points b bu ub else Points u ub bu)

def out (d : Bool) (A B : ℕ) := if d then rate A B else 0

theorem arc {x y r s : ℕ} (d : Bool) (h : if d then Points x r s else Points y s r)
    (A B : ℕ) :
    out d A B * x + out (!d) B A * y ≤ A*r + B*s := by
  cases d
  · simp only [Bool.false_eq_true, ↓reduceIte] at h
    simpa [out, add_comm] using pay h B A
  · simp only [↓reduceIte] at h
    simpa [out] using pay h A B

abbrev Prices := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

abbrev Good (i j k : Fin 3) (t p : Prices) (n : ℕ) :=
  let A := p.1
  let B := p.2.1
  let C := p.2.2.1
  let U := p.2.2.2.1
  let V := p.2.2.2.2.1
  let W := p.2.2.2.2.2
  A ≤ t.1 + rate A B + rate A C + out (i != 2) A U + out (j != 2) A V ∧
  B ≤ t.2.1 + rate B C + out (i == 0) B U + out (k != 2) B W ∧
  C ≤ t.2.2.1 + out (j == 0) C V + out (k == 0) C W ∧
  U ≤ t.2.2.2.1 + out (!(i != 2)) U A + out (!(i == 0)) U B ∧
  V ≤ t.2.2.2.2.1 + out (!(j != 2)) V A + out (!(j == 0)) V C ∧
  W ≤ t.2.2.2.2.2 + out (!(k != 2)) W B + out (!(k == 0)) W C ∧
  n ≤ A+B+C+U+V+W

set_option maxHeartbeats 1800000 in
theorem price_bound
    {a b c u v w ab ba ac ca bc cb au ua bu ub av va cv vc bw wb cw wc : ℕ}
    (ha : 1 + ab + ac + au + av ≤ a)
    (hb : 1 + ba + bc + bu + bw ≤ b)
    (hc : 1 + ca + cb + cv + cw ≤ c)
    (hu : 1 + ua + ub ≤ u)
    (hv : 1 + va + vc ≤ v)
    (hw : 1 + wb + wc ≤ w)
    (p : Points a ab ba) (q : Points a ac ca) (r : Points b bc cb)
    {i j k : Fin 3} (x : Route i a b u au ua bu ub) (y : Route j a c v av va cv vc)
    (z : Route k b c w bw wb cw wc)
    (t P : Prices) (n : ℕ) (ok : Good i j k t P n) :
    n ≤ t.1*a + t.2.1*b + t.2.2.1*c + t.2.2.2.1*u + t.2.2.2.2.1*v + t.2.2.2.2.2*w := by
  rcases P with ⟨A,B,C,U,V,W⟩
  obtain ⟨hA,hB,hC,hU,hV,hW,tot⟩ := ok
  have first {s l m o : ℕ} {d : Fin 3} (h : if d = 2 then Points o m l else Points s l m)
      (R T : ℕ) := arc (x:=s) (y:=o) (r:=l) (s:=m) (d != 2) (by simpa using h) R T
  have last {s l m o : ℕ} {d : Fin 3} (h : if d = 0 then Points s l m else Points o m l)
      (R T : ℕ) := arc (x:=s) (y:=o) (r:=l) (s:=m) (d == 0) (by simpa using h) R T
  linarith only [Nat.mul_le_mul_left A ha, Nat.mul_le_mul_left B hb,
    Nat.mul_le_mul_left C hc, Nat.mul_le_mul_left U hu, Nat.mul_le_mul_left V hv,
    Nat.mul_le_mul_left W hw, Nat.mul_le_mul_right a hA, Nat.mul_le_mul_right b hB,
    Nat.mul_le_mul_right c hC, Nat.mul_le_mul_right u hU, Nat.mul_le_mul_right v hV,
    Nat.mul_le_mul_right w hW, tot, pay p A B, pay q A C, pay r B C, first x.1 A U,
    last x.2 B U, first y.1 A V, last y.2 C V, first z.1 B W, last z.2 C W]

#print axioms pay
#print axioms arc
#print axioms price_bound
end Replication.GraphMargin.DelayCut
