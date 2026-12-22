import TetraStereo.Combinatorics.FourLawCyc

/-! The two-order criterion stated directly for lists and the ordinary three-deck. -/

namespace TetraStereo.Four.Law.Spectral.Binary.Cyclic
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

variable {G : Type} [AddCommGroup G] [Fintype G] {f h : G → ℂ}

def triple (f : G → ℂ) (a b c : G) : ℂ := ∑ d, f (d+a) * f (d+b) * f (d+c)

theorem deck_of_triples (hf : ∀ a, f a = 0 ∨ f a = 1) (hh : ∀ a, h a = 0 ∨ h a = 1)
    (eq : ∀ a b c, triple f a b c = triple h a b c) :
    Deck 3 (fun a (_ : Unit) => f a) (fun a _ => h a) := by
  have idf (a : G) : f a * f a = f a := by rcases hf a with ha|ha <;> simp [ha]
  have idh (a : G) : h a * h a = h a := by rcases hh a with ha|ha <;> simp [ha]
  intro L hl
  match L with
  | [] => rfl
  | [(a,_)] => simpa [triple,idf,idh] using eq a a a
  | [(a,_),(b,_)] => simpa [triple,idf,idh] using eq a a b
  | [(a,_),(b,_),(c,_)] => simpa [triple,mul_assoc] using eq a b c
  | _ :: _ :: _ :: _ :: _ => simp at hl; omega

variable {n : ℕ} [NeZero n] {η : ℂ}

/-- The three-deck, allowing repeated positions. -/
def threeDeck (f : ZMod n → ℂ) (a b : ZMod n) := ∑ j, f j * f (j+a) * f (j+b)

/-- The convention uses a positive Fourier exponent. -/
def fourier (f : ZMod n → ℂ) (η : ℂ) (k : ℕ) := ∑ j, f j * η^(k*j.val)

private def root_char (hη : IsPrimitiveRoot η n) : AddChar (ZMod n) ℂ where
  toFun := fun j => η^j.val
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by
    intro a b
    rw [← pow_add,ZMod.val_add]
    exact power hη.pow_eq_one (by simp [Nat.ModEq])

private theorem one_char (hn : 2 ≤ n) (hη : IsPrimitiveRoot η n) : root_char hη 1 = η := by
  haveI : Fact (1 < n) := ⟨hn⟩
  change η^(1 : ZMod n).val = η
  rw [ZMod.val_one,pow_one]

private theorem char_coeff (hη : IsPrimitiveRoot η n) (f : ZMod n → ℂ) (k : ℕ) :
    coeff (fun a (_ : Unit) => f a) (k • root_char hη) () = fourier f η k := by
  apply sum_congr rfl
  intro j _
  rw [AddChar.nsmul_apply,mul_comm]
  change f j * (η^j.val)^k = _
  rw [← pow_mul,mul_comm j.val]

private theorem triple_eq (f : ZMod n → ℂ) (a b c : ZMod n) :
    triple f a b c = threeDeck f (b-a) (c-a) := by
  unfold triple threeDeck
  conv_rhs => rw [← Equiv.sum_comp (Equiv.addRight a)]
  apply sum_congr rfl
  intro d _
  simp only [Equiv.coe_addRight,show d+a+(b-a) = d+b by abel,show d+a+(c-a) = d+c by abel]

/-- Equality of three-decks determines a binary cyclic list up to shift
if its Fourier coefficients of orders n and n/2 are nonzero. -/
theorem two_fourier_orders (hn : 2 ≤ n) (even : 2 ∣ n) (hη : IsPrimitiveRoot η n)
    {f h : ZMod n → ℂ} (hf : ∀ j, f j = 0 ∨ f j = 1) (hh : ∀ j, h j = 0 ∨ h j = 1)
    (eq : threeDeck f = threeDeck h)
    (live : fourier f η 1 * fourier f η 2 ≠ 0) :
    ∃ a, ∀ j, h j = f (a+j) := by
  have gen : Generated (1 : ZMod n) := fun j => ⟨j.val,by
    rw [nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]⟩
  have prim : IsPrimitiveRoot (root_char hη 1) n := by rwa [one_char hn]
  have span (t : AddChar (ZMod n) ℂ) : ∃ k : ℕ, t = k • root_char hη := by
    obtain ⟨k,hk⟩ := multiple (t := t) (s := root_char hη) gen (by
      rw [IsPrimitiveRoot.iff_orderOf.mp prim,orderOf_dvd_iff_pow_eq_one,← t.map_nsmul_eq_pow,
        nsmul_eq_mul,ZMod.natCast_self,zero_mul,t.map_zero_eq_one])
    exact ⟨k,hk.symm⟩
  have deck := deck_of_triples hf hh (fun a b c => by rw [triple_eq,triple_eq,eq])
  rw [← char_coeff hη,← char_coeff hη,one_smul] at live
  obtain ⟨a,ha⟩ := two_orders gen prim (by omega) even (fun t _ _ => span t)
    (fun j _ => hf j) (fun j _ => hh j) deck (left_ne_zero_of_mul live) (right_ne_zero_of_mul live)
  exact ⟨a,fun j => congrFun (congrFun ha j) ()⟩

assert_kernel_only two_fourier_orders
#print axioms two_fourier_orders

end
end TetraStereo.Four.Law.Spectral.Binary.Cyclic
