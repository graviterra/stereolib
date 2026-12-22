import TetraStereo.Gaussian.ScalarDyadic

/-!
# Graviterra — explicit binary injection into the ordinary scalar field

The co-countable conclusion has genuine instances. This proof constructs
a different compatible integer for each binary sequence.
-/

noncomputable section
namespace Graviterra.Dyadic
open Function Set Cardinal
open scoped Cardinal

def code (s : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n+1 => code s n + if s n then 2^n else 0

lemma code_mod (s : ℕ → Bool) {m n : ℕ} (h : m ≤ n) :
    (code s n : Res m) = ↑(code s m) := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    have hz : ((2^n : ℕ) : Res m) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (pow_dvd_pow _ h)
    rw [code,Nat.cast_add,ih]
    split <;> simp only [hz,Nat.cast_zero,add_zero]

def integer (s : ℕ → Bool) : Int2 :=
  ⟨fun n => (code s n : Res n),fun _ _ le => (map_natCast _ _).trans (code_mod s le)⟩

lemma code_lt (s : ℕ → Bool) (n : ℕ) : code s n < 2^n := by
  induction n with
  | zero => simp [code]
  | succ n ih =>
    rw [code,pow_succ,mul_two]
    split
    · exact Nat.add_lt_add_right ih _
    exact Nat.add_lt_add_of_lt_of_le ih (Nat.zero_le _)

theorem integer_inj : Injective integer := by
  intro s t h
  have he (n) : code s n = code t n := by
    have hm : (code s n : Res n) = ↑(code t n) := congrArg (ev n) h
    have hl := congrArg ZMod.val hm
    rwa [ZMod.val_natCast_of_lt (code_lt s n),ZMod.val_natCast_of_lt (code_lt t n)] at hl
  funext n
  have hn := he (n+1)
  rw [code,code,he n] at hn
  have heq := Nat.add_left_cancel hn
  cases hs : s n <;> cases ht : t n <;> simp [hs,ht] at heq ⊢
  exact (pow_ne_zero n (by decide : (2 : ℕ) ≠ 0)) heq.symm

def number (s : ℕ → Bool) : Field2 := algebraMap Int2 Field2 (integer s)

theorem number_inj : Injective number :=
  (IsFractionRing.injective Int2 Field2).comp integer_inj

theorem outside {bad : Set Field2} (h : bad.Countable) : ∃ z : Field2, z ∉ bad := by
  by_contra! hall
  have hc : (Set.univ : Set (ℕ → Bool)).Countable :=
    (h.preimage number_inj).mono (fun s _ => hall (number s))
  letI := Set.countable_univ_iff.mp hc
  obtain ⟨f,hf⟩ := exists_surjective_nat (ℕ → Bool)
  obtain ⟨n,hn⟩ := hf fun i => !f i i
  have ne : f n n = !f n n := congrFun hn n
  cases eq : f n n <;> simp [eq] at ne

#print axioms number_inj
#print axioms outside

end Graviterra.Dyadic
end
