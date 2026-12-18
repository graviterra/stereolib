import TetraStereo.Combinatorics.UniversalMolClarPackedRows

/-! # A decoder for the highest set bit certifies independence -/
namespace TetraStereo.Clar.Packed
open Equiv Columns Matching Masks Finset
open scoped Classical
section
set_option exponentiation.threshold 8192

inductive Tree where
  | leaf (key : ℕ)
  | fork (even odd : Tree)

def Tree.read : Tree → ℕ → ℕ
  | .leaf k, _ => k
  | .fork e o, i => if i % 2 = 0 then e.read (i/2) else o.read (i/2)

structure Decoder where
  extra : ℕ
  skip : ℕ
  tree : Tree

/-- A bounded binary search. The certificate explicitly checks the
range in which its answer is the highest set bit. -/
def locate (x : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | h+1, lo =>
    let m := lo + 2^h
    if x < 2^m then locate x h lo else locate x h m

theorem search (x h lo : ℕ) (live : x ≠ 0)
    (a : lo ≤ x.log2) (b : x.log2 < lo + 2^h) :
    locate x h lo = x.log2 := by
  induction h generalizing lo with
  | zero => simp only [locate,pow_zero] at *;omega
  | succ h ih =>
    rw [locate]
    split
    · rename_i e; exact ih lo a ((Nat.log2_lt live).mpr e)
    rename_i e
    rw [pow_succ] at b
    exact ih _ ((Nat.le_log2 live).mpr (not_lt.mp e)) (by omega)

def slot (b : Decoder) (a : Token) :=
  if a.1 = b.skip then b.extra else locate a.2 13 0
def test (b : Decoder) (a : Token) : Bool :=
  (a.1 == b.skip || (a.2 != 0 && decide (a.2 < 2^8192))) && b.tree.read (slot b a) == a.1

def check (b : Decoder) (A B : List Token) : Bool :=
  A.all fun p => B.all fun q => test b (merge p q)

theorem join {b : Decoder} {A B C : List Token} (h : check b A C = true)
    (k : check b B C = true) : check b (A ++ B) C = true := by
  simp only [check,List.all_append,Bool.and_eq_true] at *
  exact ⟨h,k⟩

variable {n : ℕ} {E : Fin n → Fin n → Prop} {g : Patch (Fin n)} {w : Tests n}
  {b : Decoder} {d e : Double E}

def Sound (E : Fin n → Fin n → Prop) (w : Tests n) (b : Decoder) :=
  ∀ d : Double E, test b (double w d) = true

theorem sound (h : check b (tokens g w) (tokens g w) = true) : Sound g.edge w b := by
  intro d
  obtain ⟨p,hp,q,hq,u⟩ := generated w d
  simp only [check,List.all_eq_true] at h
  rw [u]
  exact h _ hp _ hq

theorem Sound.spec (ok : Sound E w b) (d : Double E) :
    (key d = b.skip ∨ ((double w d).2 ≠ 0 ∧ (double w d).2 < 2^8192)) ∧ b.tree.read (slot b (double w d)) = key d := by
  have t := ok d
  rw [test,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,bne_iff_ne,
    decide_eq_true_eq,beq_iff_eq] at t
  exact t

theorem Sound.unique (ok : Sound E w b)
    (h : slot b (double w d) = slot b (double w e)) : d = e := by
  apply key_inj
  rw [←(ok.spec d).2,←(ok.spec e).2,h]

theorem Sound.slot_eq (ok : Sound E w b) (d : Double E) (ne : key d ≠ b.skip) :
    slot b (double w d) = (double w d).2.log2 := by
  obtain ⟨z,h⟩ := (ok.spec d).1.resolve_left ne
  rw [slot,if_neg (show (double w d).1 ≠ _ from ne)]
  exact search _ _ _ z (Nat.zero_le _) ((Nat.log2_lt z).mpr h)

theorem Sound.pivot (ok : Sound E w b) (d : Double E) (ne : key d ≠ b.skip) :
    slot b (double w d) < w.width ∧ compatible d (outcome w (slot b (double w d))) := by
  rw [ok.slot_eq d ne]
  exact (bit _ _ _).mp (Nat.testBit_log2 ((ok.spec d).1.resolve_left ne).1)

theorem Sound.higher (ok : Sound E w b) {k : ℕ} (hk : k < w.width) (h : compatible e (outcome w k))
    (ne : key e ≠ b.skip) : k ≤ slot b (double w e) := by
  rw [ok.slot_eq e ne]
  have ht := (bit w e k).mpr ⟨hk,h⟩
  have live : (double w e).2 ≠ 0 := by intro z; simp [z] at ht
  rw [Nat.le_log2 live]
  exact le_of_not_gt fun lt => Bool.noConfusion (ht.symm.trans (Nat.testBit_lt_two_pow lt))

theorem Sound.eliminate (ok : Sound E w b) (a : Double E → ℂ)
    (rel : ∀ z, ∑ d, a d * entry d z = 0) (skip : ∀ d, key d = b.skip → a d = 0) :
    ∀ d, a d = 0 := by
  by_contra! bad
  obtain ⟨d,hd⟩ := bad
  obtain ⟨u,hu,high⟩ := (univ.filter fun e => a e ≠ 0).exists_max_image
    (fun e => slot b (double w e)) ⟨d,mem_filter.mpr ⟨mem_univ _,hd⟩⟩
  have nz := (mem_filter.mp hu).2
  obtain ⟨lt,pass⟩ := ok.pivot u (fun k => nz (skip _ k))
  have h := rel (outcome w (slot b (double w u)))
  rw [sum_eq_single_of_mem u (mem_univ _)] at h
  · simp [entry,pass,nz] at h
  intro e _ ne
  by_cases z : a e = 0
  · simp [z]
  have low := high e (mem_filter.mpr ⟨mem_univ _,z⟩)
  have miss : ¬ compatible e (outcome w (slot b (double w u))) := fun k =>
    ne (ok.unique (le_antisymm low (ok.higher lt k (fun f => z (skip e f)))))
  simp [entry,miss]

assert_kernel_only sound
assert_kernel_only Sound.eliminate
end
end TetraStereo.Clar.Packed
