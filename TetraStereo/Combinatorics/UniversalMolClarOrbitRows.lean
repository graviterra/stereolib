import TetraStereo.Combinatorics.UniversalMolClarCompressed

/-! # Checking identical Z columns by walking along matching edges -/
namespace TetraStereo.Clar.Packed
open Matching Columns Finset MvPolynomial
open scoped Classical
section
variable {n : ℕ} {g : Patch (Fin (n+1))} {a b c d : Record} {bits : ℕ}

def row (n bits : ℕ) (a : Record) := field n bits a.1
def back (n bits : ℕ) (a : Record) := field n bits a.2
def seen (a b : Record) (bits : ℕ) (z : Fin (n+1)) : ℕ → Fin (n+1) → Bool
  | 0, i => row n bits a i == z
  | k+1, i => row n bits a i == z || row n bits b i == z ||
    seen a b bits z k (back n bits a (row n bits b i))

def onRow (a : Record) (bits : ℕ) (z : Bits (Fin (n+1))) :=
  ∀ i, z (.inl (row n bits a i)) = z (.inr i)

theorem connected (ha : legal g bits a = true) {z : Bits (Fin (n+1))}
    (p : onRow a bits z) (q : onRow b bits z)
    (t : Fin (n+1)) (k : ℕ) (i : Fin (n+1)) (h : seen a b bits t k i = true) :
    z (.inl t) = z (.inr i) := by
  induction k generalizing i with
  | zero =>
    simp only [seen,beq_iff_eq] at h
    rw [←h,p]
  | succ k ih =>
    simp only [seen,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with (h|h)|h
    · rw [←h,p]
    · rw [←h,q]
    have prev (x) : row n bits a (back n bits a x) = x := by
      obtain ⟨P,e⟩ := valid ha
      obtain ⟨j,rfl⟩ := P.val.surjective x
      have u : P.val j = row n bits a j := congrFun e _
      rw [u]
      simp only [legal,List.all_eq_true,List.mem_finRange,true_implies,Bool.and_eq_true,
        beq_iff_eq] at ha
      exact congrArg (row n bits a) (ha j).2
    rw [ih _ h,←p,prev,q]

def forces (n bits : ℕ) (a b c : Record) :=
  (List.finRange (n+1)).all fun i => seen a b bits (row n bits c i) n i

theorem transfer (ha : legal g bits a = true) {z : Bits (Fin (n+1))}
    (p : onRow a bits z) (q : onRow b bits z)
    (h : forces n bits a b c = true) : onRow c bits z :=
  fun i => connected ha p q _ _ _ (List.all_eq_true.mp h i (List.mem_finRange _))

def agreeZ (n bits : ℕ) (a b c d : Record) :=
  forces n bits a b c && forces n bits a b d &&
    forces n bits c d a && forces n bits c d b

theorem corner_entry {P Q : Drawing g.edge}
    (p : (P.val : Fin (n+1) → Fin (n+1)) = row n bits a)
    (q : (Q.val : Fin (n+1) → Fin (n+1)) = row n bits b) (z : Bits (Fin (n+1))) :
    entry (duo P Q) z = if onRow a bits z ∧ onRow b bits z then 1 else 0 := by
  have hp : fits P.val z ↔ onRow a bits z := by rw [fits,onRow,p]
  have hq : fits Q.val z ↔ onRow b bits z := by rw [fits,onRow,q]
  rw [← corner,←factor _ _ _ (show code P.val Q.val = (duo P Q).val from rfl),
    map_mul,eval_dimer,eval_dimer,hp,hq]
  split_ifs <;> simp_all

theorem same_entry {P Q R S : Drawing g.edge}
    (ha : legal g bits a = true) (hc : legal g bits c = true)
    (p : (P.val : Fin (n+1) → Fin (n+1)) = row n bits a)
    (q : (Q.val : Fin (n+1) → Fin (n+1)) = row n bits b)
    (r : (R.val : Fin (n+1) → Fin (n+1)) = row n bits c)
    (s : (S.val : Fin (n+1) → Fin (n+1)) = row n bits d)
    (h : agreeZ n bits a b c d = true) : entry (duo P Q) = entry (duo R S) := by
  simp only [agreeZ,Bool.and_eq_true] at h
  funext z
  rw [corner_entry p q,corner_entry r s]
  have k : (onRow a bits z ∧ onRow b bits z) ↔ (onRow c bits z ∧ onRow d bits z) :=
    ⟨fun t => ⟨transfer ha t.1 t.2 h.1.1.1,transfer ha t.1 t.2 h.1.1.2⟩,
     fun t => ⟨transfer hc t.1 t.2 h.1.2,transfer hc t.1 t.2 h.2⟩⟩
  simp only [k]

assert_kernel_only same_entry
end
end TetraStereo.Clar.Packed
