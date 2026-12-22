import TetraStereo.Gaussian.HatArithmeticStandard
import TetraStereo.Gaussian.HatArithmeticBits
import TetraStereo.Gaussian.ScalarFractions

/-!
# Graviterra — ordinary dyadic orders from compatible residues

Divisibility in the compatible ring can be tested at every finite level.
The standard-part map chooses compatible cofactors from any pointwise
solutions. This identifies the finite cutoff with genuine power divisibility
and supplies a least clearing exponent for every field element.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Orders

open Filter Graviterra.Dyadic

theorem from_all (a b : Int2) (h : ∀ n, ev n a ∣ ev n b) : a ∣ b := by
  choose q hq using h
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let z : ℕ → ℤ := fun n => (q n).val
  refine ⟨standardPart u z,Graviterra.Dyadic.ext fun m => ?_⟩
  obtain ⟨n,hm,he⟩ := (((eventually_ge_atTop m).filter_mono hu).and
    (fixed_eventually u z m)).exists
  have ha : reduce hm (ev n a) = ev m a := a.property m n hm
  have hb : reduce hm (ev n b) = ev m b := b.property m n hm
  have hr : reduce hm (q n) = ev m (standardPart u z) := by
    rw [← ZMod.natCast_zmod_val (q n),map_natCast]
    dsimp only [z] at he
    rw [Int.cast_natCast] at he
    exact he
  rw [map_mul,← hb,hq,map_mul,ha,hr]

theorem bits_iff (a : Int2) {m n : ℕ} (h : m ≤ n) :
    m ≤ bits n ((ev n a).val : ℤ) ↔ ev m a = 0 := by
  rw [le_bits h,← lift_val h a,ZMod.natCast_eq_zero_iff]
  exact_mod_cast Iff.rfl

theorem power_iff (a : Int2) (m : ℕ) : (2:Int2)^m ∣ a ↔ ev m a = 0 := by
  constructor
  · rintro ⟨b,rfl⟩
    have hz : (2:Res m)^m = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using ZMod.natCast_self (2^m)
    rw [map_mul,map_pow,map_ofNat,hz,zero_mul]
  intro ha
  apply from_all
  intro n
  rcases le_total n m with h|h
  · have he : reduce h (ev m a) = ev n a := a.property n m h
    rw [← he,ha,map_zero]
    exact dvd_zero _
  have hv := (le_bits h).mp ((bits_iff a h).mpr ha)
  have hn : (2:ℕ)^m ∣ (ev n a).val := by exact_mod_cast hv
  rw [map_pow,map_ofNat,← ZMod.natCast_zmod_val (ev n a)]
  simpa only [Nat.coe_castRingHom,Nat.cast_pow,Nat.cast_ofNat] using
    (map_dvd (Nat.castRingHom (Res n)) hn)

theorem clears_power {a : Int2} (h : a ≠ 0) : ∃ m : ℕ, a ∣ 2^m := by
  obtain ⟨m,hm⟩ := witness h
  refine ⟨m,from_all _ _ fun i => ?_⟩
  obtain ⟨c,hc⟩ := cofactor hm i
  exact ⟨c,by rw [map_pow,map_ofNat,hc,Nat.cast_pow,Nat.cast_ofNat]⟩

def ClearsAt (x : Field2) (m : ℕ) := ∃ a : Int2, (2:Field2)^m * x = algebraMap Int2 Field2 a

theorem clears_some (x : Field2) : ∃ m, ClearsAt x m := by
  obtain ⟨a,b,hb,he⟩ := ScalarFractions.ratio (D := Int2) x
  obtain ⟨m,c,hc⟩ := clears_power hb
  refine ⟨m,a*c,?_⟩
  have hv := congrArg (algebraMap Int2 Field2) hc
  rw [map_mul,map_pow,map_ofNat] at hv
  rw [hv,map_mul,← he,mul_comm _ x,mul_assoc]

open scoped Classical in
def needed (x : Field2) := Nat.find (clears_some x)

theorem least (x : Field2) (m : ℕ) : needed x ≤ m ↔ ClearsAt x m := by
  classical
  have h : ClearsAt x (needed x) := Nat.find_spec (clears_some x)
  refine ⟨fun hm => ?_,fun h' => Nat.find_min' (clears_some x) h'⟩
  obtain ⟨a,ha⟩ := h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hm
  exact ⟨a*2^k,by rw [hk,pow_add,map_mul,map_pow,map_ofNat,← ha,mul_right_comm]⟩


def numerator (x : Field2) := ((least x (needed x)).mp le_rfl).choose

theorem numerator_eq (x : Field2) :
    (2:Field2)^needed x * x = algebraMap Int2 Field2 (numerator x) :=
  ((least x (needed x)).mp le_rfl).choose_spec

theorem integral_of_even {x : Field2} (h : (2:Int2) ∣ numerator x) : needed x = 0 := by
  obtain ⟨a,ha⟩ := h
  have h2 : (2:Field2) ≠ 0 := by
    have he := (IsFractionRing.injective Int2 Field2).ne (by norm_num : (2:Int2) ≠ 0)
    rwa [map_ofNat,map_zero] at he
  have he := numerator_eq x
  cases hn : needed x with
  | zero => rfl
  | succ n =>
    rw [hn,pow_succ',ha,map_mul,map_ofNat,mul_assoc] at he
    have hl := (least x n).mpr ⟨a,mul_left_cancel₀ h2 he⟩
    omega

def positiveOrder (n : ℕ) (x : Field2) := bits n ((ev n (numerator x)).val : ℤ)

theorem positive_iff (x : Field2) {m n : ℕ} (hm : 0 < m) (h : m ≤ n) :
    m ≤ positiveOrder n x ↔ ∃ a : Int2, x = 2^m * algebraMap Int2 Field2 a := by
  rw [positiveOrder,bits_iff _ h,← power_iff]
  constructor
  · rintro ⟨a,ha⟩
    have h0 := integral_of_even (x := x) ((dvd_pow_self _ hm.ne').trans ⟨a,ha⟩)
    have he := numerator_eq x
    rw [h0,pow_zero,one_mul,ha,map_mul,map_pow,map_ofNat] at he
    exact ⟨a,he⟩
  rintro ⟨a,ha⟩
  have h0 : needed x = 0 := Nat.eq_zero_of_le_zero ((least x 0).mpr
    ⟨2^m*a,by rw [pow_zero,one_mul,ha,map_mul,map_pow,map_ofNat]⟩)
  refine ⟨a,IsFractionRing.injective Int2 Field2 ?_⟩
  rw [← numerator_eq,h0,pow_zero,one_mul,ha,map_mul,map_pow,map_ofNat]

#print axioms from_all
#print axioms bits_iff
#print axioms power_iff
#print axioms clears_some
#print axioms least
#print axioms positive_iff

end Graviterra.Hat.Arithmetic.Orders
