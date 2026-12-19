import TetraStereo.Combinatorics.UniversalRingNetworkQuinolReadout

/-!
# Exact noise limit for planar hydroquinone registration

Each address has one scalar H···H distance per conformer. Coordinates
and the readout error bound are in hundredths of an ångström. Both
copies can have independently perturbed measurements.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuinol
open HexagonStrip Universal.Choice.Orbit Equiv Recover Flex Set Quinol
noncomputable section

def low : ℝ := √(89289 - 248 * √3 * amp)
def high : ℝ := √(89289 + 248 * √3 * amp)
def middle := (low + high) / 2
def radius := (high - low) / 2

theorem numerical :
    224.52326 < low ∧ low < 224.52328 ∧ 358.00460 < high ∧ high < 358.00462 := by
  have sq : (√3 * amp)^2 = 24576 := by norm_num [mul_pow,amp_sq]
  have a : 156.767343 < √3 * amp := by nlinarith only [spread,sq]
  have b : √3 * amp < 156.767344 := by nlinarith only [spread,sq]
  unfold low high
  rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 224.52326),
    Real.sqrt_lt' (by norm_num : (0:ℝ) < 224.52328),
    Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 358.00460),
    Real.sqrt_lt' (by norm_num : (0:ℝ) < 358.00462)]
  exact ⟨by linarith only [b],by linarith only [a],by linarith only [a],by linarith only [b]⟩

theorem limits :
    66.74066 < radius ∧ radius < 66.74068 ∧
    291.26393 < middle ∧ middle < 291.26395 := by
  unfold radius middle
  obtain ⟨a,b,c,d⟩ := numerical
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem planar_value {E : Table Site} (h : E ∈ Planar) :
    lengthAt E = low ∨ lengthAt E = high := by
  obtain ⟨y,k,rfl⟩ := h
  have a : (y true)^2 = amp^2 := by simpa [amp_sq] using k true
  rw [lengthAt,probe_sq _ _ k]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with e|e
  · left
    rw [e,low]
  right
  rw [e,mul_neg,sub_neg_eq_add,high]

variable {g k : Perm Site} {r t : ℝ}

theorem levels (a : g ∈ K) :
    ((ideal g).1 = low ∨ (ideal g).1 = high) ∧
    ((ideal g).2 = low ∨ (ideal g).2 = high) :=
  ⟨planar_value (planar_closed _ cis_mem _ a),planar_value (planar_closed _ trans_mem _ a)⟩

abbrev Readout := Perm Site → ℝ × ℝ
def Measured (r : ℝ) (u : Readout) := ∀ g ∈ K,
  |(u g).1 - (ideal g).1| ≤ r ∧ |(u g).2 - (ideal g).2| ≤ r

def word (t : ℝ) (x : ℝ × ℝ) := (decide (x.1 < t),decide (x.2 < t))

theorem one_cut {u : Readout} (a : g ∈ K) (h : Measured r u)
    (l : low + r < t) (b : t ≤ high - r) :
    word t (u g) = Code ideal g := by
  have p {x y : ℝ} (noise : |x - y| ≤ r) (v : y = low ∨ y = high) :
      decide (x < t) = short y := by
    unfold short
    obtain ⟨_,sm,big,_⟩ := numerical
    rcases v with rfl|rfl
    · rw [decide_eq_true (by linarith only [(abs_le.mp noise).2,l] : x < t),
        decide_eq_true (by linarith only [sm] : low < 290)]
    rw [decide_eq_false (by linarith only [(abs_le.mp noise).1,b] : ¬x < t),
      decide_eq_false (by linarith only [big] : ¬high < 290)]
  exact Prod.ext (p (h g a).1 (levels a).1) (p (h g a).2 (levels a).2)

theorem compare {u v : Readout} (a : k ∈ K) (b : g ∈ K)
    (hu : Measured r u) (hv : Measured r v) (l : low + r < t) (h : t ≤ high - r) :
    word t (u k) = word t (v g) ↔ k = g := by
  rw [one_cut a hu l h,one_cut b hv l h]
  exact contact_iff accurate_ideal accurate_ideal a b

theorem midpoint (h : r < radius) :
    low + r < middle ∧ middle ≤ high - r := by
  unfold radius at h
  unfold middle
  constructor <;> linarith

/-- Exact input collapse is possible at and beyond the critical radius. -/
theorem collapse (h : radius ≤ r) : Measured r (fun _ => (middle,middle)) := by
  have p {y : ℝ} (v : y = low ∨ y = high) : |middle-y| ≤ r := by
    unfold radius at h
    unfold middle
    obtain ⟨_,a,b,_⟩ := numerical
    rw [abs_le]
    rcases v with rfl|rfl <;> constructor <;> linarith
  exact fun _ a => ⟨p (levels a).1,p (levels a).2⟩

assert_kernel_only numerical
assert_kernel_only limits
assert_kernel_only planar_value
assert_kernel_only levels
assert_kernel_only one_cut
assert_kernel_only compare
assert_kernel_only midpoint
assert_kernel_only collapse
end
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuinol
