import TetraStereo.Combinatorics.UniversalMolClarPhysicalReadings50

/-! # Obstructions from one binary collision on the 50-site patch

Each 64-bit site field contains a 50-bit common twist solution,
one bit for the orientation of the second pair, a six-bit
cluster representative and a six-bit component colour. Equal
representatives imply blindness. Distinct colours prove that
the sites belong to different loops, also implying blindness.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Patch50 Packed Matching
open scoped Classical

def fieldAt (n : ℕ) (i : Site) := n >>> (64*number i)

def color (n : ℕ) (i : Site) := (fieldAt n i >>> 57) % 64

def decode (k : ℕ) : Site :=
  if a : k < 25 then .inr ⟨k,a⟩ else .inl ⟨(k-25)%25,Nat.mod_lt _ (by decide)⟩

def root (n : ℕ) (i : Site) := decode ((fieldAt n i >>> 51) % 64)

def orient (n : ℕ) (i : Site) := (fieldAt n i).testBit 50

def vectorAt (n : ℕ) (i : Site) := bits (fieldAt n i)

def paired {T : Type*} (d : Record) (x : Site → T) :=
  ∀ k : Idx, x (.inl (row 24 5 d k)) = x (.inr k)

def check (k : Test) (n : ℕ) :=
  let u := (witnesses k).left
  let v := (witnesses k).right
  paired u.p (color n) ∧ paired u.q (color n) ∧
    ∀ i : Site,
      let x := vectorAt n i
      let y := moves x (tip i (root n i))
      paired u.p x ∧ paired u.q y ∧
        (if orient n i then paired v.q x ∧ paired v.p y else paired v.p x ∧ paired v.q y)

variable {k : Test} {n : ℕ} {i j : Site}

theorem color_eq (h : check k n) (e : joined (P k) (Q k) i j) :
    color n i = color n j := by
  let x := fun t => decide (color n t = color n j)
  have v : flat (P k) (Q k) x := by
    constructor
    · intro a
      simp only [x,P,(trade_matches k a).1,h.1 a]
    intro a
    simp only [x,Q,(trade_matches k a).2.1,h.2.1 a]
  simpa [x] using e x v

theorem paired_fit {d : Record} {f : Draw} {x : Bits Idx}
    (a : ∀ i, f.val i = row 24 5 d i) (v : paired d x) : fits f.val x := by
  intro t
  rw [a,v t]

theorem rooted (h : check k n) (i : Site) :
    Cluster (P k) (Q k) (R k) (S k) i (root n i) := by
  obtain ⟨a,b,c⟩ := h.2.2 i
  have u : Solves (P k) (Q k) i (root n i) (vectorAt n i) :=
    ⟨paired_fit (f := P k) (fun l => (trade_matches k l).1) a,
      paired_fit (f := Q k) (fun l => (trade_matches k l).2.1) b⟩
  split at c
  · exact .inr ⟨_,u,paired_fit (f := S k) (fun l => (trade_matches k l).2.2.2) c.1,
      paired_fit (f := R k) (fun l => (trade_matches k l).2.2.1) c.2⟩
  exact .inl ⟨_,u,paired_fit (f := R k) (fun l => (trade_matches k l).2.2.1) c.1,
    paired_fit (f := S k) (fun l => (trade_matches k l).2.2.2) c.2⟩

def survives (n : ℕ) (i j : Site) := color n i = color n j ∧ root n i ≠ root n j

theorem forced (a : i ≠ j) (ok : SufficientPair G.edge i j) (h : check k n) :
    survives n i j := by
  obtain ⟨v,u⟩ := necessary a ok k
  refine ⟨color_eq h v,fun t => u ?_⟩
  exact (rooted h i).trans (t.symm ▸ (rooted h j).symm)

assert_kernel_only color_eq
assert_kernel_only rooted
assert_kernel_only forced
end TetraStereo.Clar.Physical.Tile
