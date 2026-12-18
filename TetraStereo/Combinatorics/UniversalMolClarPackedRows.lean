import TetraStereo.Combinatorics.UniversalMolClarVeto
import Mathlib.Data.Nat.Log

/-! # Bit-parallel triangular certificates

Store tests by site, not by matrix entry. The incidence vector of
a pair of drawings is the intersection of two binary masks. We
give a decoder that must recover every doubled drawing from the
index of its last nonzero row. A single reserved key may be sent
to an extra slot and left out of the triangular minor.
-/
namespace TetraStereo.Clar.Packed
open Equiv Columns Matching Masks
open scoped Classical
section

structure Tests (n : ℕ) where
  width : ℕ
  left : Fin n → ℕ
  right : Fin n → ℕ

variable {n : ℕ} {E : Fin n → Fin n → Prop} {g : Patch (Fin n)}

def outcome (w : Tests n) (k : ℕ) : Bits (Fin n) :=
  Sum.elim (fun j => (w.left j).testBit k) (fun i => (w.right i).testBit k)

def agree (w : Tests n) (f : Fin n → Fin n) : List (Fin n) → ℕ
  | [] => 2 ^ w.width - 1
  | i::L => ((2 ^ w.width - 1) ^^^ (w.left (f i) ^^^ w.right i)) &&& agree w f L

def mask (w : Tests n) (f : Fin n → Fin n) := agree w f (List.finRange n)

theorem agree_spec (w : Tests n) (f : Fin n → Fin n) (L : List (Fin n)) (k : ℕ) :
    (agree w f L).testBit k = true ↔ k < w.width ∧
      ∀ i ∈ L, outcome w k (.inl (f i)) = outcome w k (.inr i) := by
  induction L with
  | nil => simp [agree,Nat.testBit_two_pow_sub_one]
  | cons i L ih =>
    simp only [agree,Nat.testBit_and,Bool.and_eq_true,ih,Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,List.forall_mem_cons,outcome,Sum.elim_inl,Sum.elim_inr]
    by_cases h : k < w.width
    · cases (w.left (f i)).testBit k <;> cases (w.right i).testBit k <;> simp [h]
    simp [h]

theorem spec (w : Tests n) (P : Perm (Fin n)) (k : ℕ) :
    (mask w P).testBit k = true ↔ k < w.width ∧ fits P (outcome w k) := by
  simp [mask,agree_spec,fits]

abbrev Token := ℕ × ℕ
def token (w : Tests n) (f : Fin n → Fin n) : Token := (encode f,mask w f)
def tokens (g : Patch (Fin n)) (w : Tests n) := (Search.all g).map (token w)

theorem mem_token {w : Tests n} {a : Token} :
    a ∈ tokens g w ↔ ∃ P : Drawing g.edge, token w P.val = a := by
  simp only [tokens,List.mem_map,Search.mem_all]
  constructor
  · rintro ⟨f,⟨P,rfl⟩,e⟩
    exact ⟨P,e⟩
  · rintro ⟨P,rfl⟩
    exact ⟨_,⟨P,rfl⟩,rfl⟩

def merge (p q : Token) : Token := (p.1 ||| q.1,p.2 &&& q.2)

noncomputable def double (w : Tests n) (d : Double E) : Token :=
  merge (token w (pair d).1) (token w (pair d).2)

theorem bit (w : Tests n) (d : Double E) (k : ℕ) :
    (double w d).2.testBit k = true ↔ k < w.width ∧ compatible d (outcome w k) := by
  simp only [double,merge,token,Nat.testBit_and,Bool.and_eq_true,spec,compatible]
  tauto

theorem realize (w : Tests n) {P Q : Perm (Fin n)} (hp : Allowed E P) (hq : Allowed E Q) :
    ∃ d : Double E, double w d = merge (token w P) (token w Q) := by
  let d : Double E := ⟨code P Q,⟨(P,Q),hp,hq,rfl⟩⟩
  refine ⟨d,Prod.ext (key_eq.mpr rfl) (Nat.eq_of_testBit_eq fun k => ?_)⟩
  have eq := congrArg (MvPolynomial.eval (pt (outcome w k))) (factor P Q d rfl)
  rw [corner,map_mul,eval_dimer,eval_dimer,entry] at eq
  have h : compatible d (outcome w k) ↔ fits P (outcome w k) ∧ fits Q (outcome w k) := by
    split_ifs at eq <;> simp_all
  apply Bool.eq_iff_iff.mpr
  rw [bit,h]
  simp only [merge,token,Nat.testBit_and,Bool.and_eq_true,spec]
  tauto

theorem generated (w : Tests n) (d : Double g.edge) :
    ∃ p ∈ tokens g w, ∃ q ∈ tokens g w, double w d = merge p q :=
  ⟨_,mem_token.mpr ⟨⟨_,d.property.choose_spec.1⟩,rfl⟩,
   _,mem_token.mpr ⟨⟨_,d.property.choose_spec.2.1⟩,rfl⟩,rfl⟩

theorem generate {w : Tests n} {p q : Token} (hp : p ∈ tokens g w) (hq : q ∈ tokens g w) :
    ∃ d : Double g.edge, double w d = merge p q := by
  obtain ⟨P,rfl⟩ := mem_token.mp hp
  obtain ⟨Q,rfl⟩ := mem_token.mp hq
  exact realize w P.property Q.property

assert_kernel_only bit
assert_kernel_only realize
end
end TetraStereo.Clar.Packed
