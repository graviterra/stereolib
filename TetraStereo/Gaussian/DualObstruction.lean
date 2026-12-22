import TetraStereo.Gaussian.DualNecessity
import TetraStereo.Gaussian.DualProduct
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.CharP.Algebra

/-!
# Graviterra — descent from near-one squares to a complementary projection

For ADJOINT-PAIR §1 the rational interpolation can be replaced by two
polynomials, 1 + σ(a)w^(2n) and 1 + a⁻¹w^(2n). Both have square roots
for large n. The quotient of the transformed roots gives a square root
of a without requiring any continuity of σ. The local square hypothesis
is made on small normed subfields, which may differ for each coefficient.
-/

noncomputable section
namespace Graviterra.Dual

open Filter Topology

universe u
variable {L : Type u} [Field L]

/-- The local arithmetic input. For each coefficient, choose a normed
subfield containing that coefficient and w, in which w contracts and
a neighborhood of 1 consists of squares. -/
def LocalSquares (w : L) : Prop :=
  ∀ b : L, ∃ (E : Type u) (_ : NormedField E) (ι : E →+* L) (v d : E),
    ι v = w ∧ ι d = b ∧ ‖v‖ < 1 ∧
    ∀ᶠ x in 𝓝 (1 : E), ∃ y : E, y^2 = x

theorem LocalSquares.large {w : L} (H : LocalSquares w) (b : L) :
    ∀ᶠ n : ℕ in atTop, ∃ z : L, z ≠ 0 ∧ z^2 = 1 + b*(w^n)^2 := by
  obtain ⟨E,_,ι,v,d,hv,hd,hc,hs⟩ := H b
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc
  have ht' : Tendsto (fun n : ℕ => 1+d*(v^n)^2) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : E))).add
      ((tendsto_const_nhds (x := d)).mul (ht.pow 2))
  filter_upwards [ht'.eventually hs, ht'.eventually_ne one_ne_zero] with n h hn
  obtain ⟨y,hy⟩ := h
  have hy0 : y ≠ 0 := by
    intro hy0
    apply hn
    rw [← hy, hy0, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  exact ⟨ι y, (map_ne_zero ι).mpr hy0,
    by rw [← map_pow, hy, map_add, map_one, map_mul, map_pow, map_pow, hv, hd]⟩

/-- No assumption on the image of a normed subfield under σ. -/
theorem roots_of_contraction {w : L} (H : LocalSquares w)
    (σ : L ≃+* L) (inv : Function.Involutive σ) (hw : σ w * w = 1) :
    ∀ a : L, ∃ r : L, r^2 = a := by
  intro a
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  obtain ⟨n,⟨y,_,hy⟩,z,hz0,hz⟩ := ((H.large (σ a)).and (H.large a⁻¹)).exists
  have hσ : (σ y)^2 = 1 + a*((σ w)^n)^2 := by
    rw [← map_pow, hy, map_add, map_one, map_mul, inv a, map_pow, map_pow]
  have hw' : ((σ w)^n)^2 * (w^n)^2 = 1 := by
    rw [← mul_pow, ← mul_pow, hw, one_pow, one_pow]
  refine ⟨σ y * w^n / z, ?_⟩
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hz0), mul_pow, hσ, hz, add_mul, one_mul,
    mul_assoc, hw', mul_one, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ ha, one_mul, add_comm]

theorem field_obstruction [CharZero L] {w : L} (H : LocalSquares w)
    (σ : L ≃+* L) (inv : Function.Involutive σ) (hw : σ w * w = 1)
    {s : L} (hs : s^2 = -7) (hs' : σ s = s)
    {c : L} (hc : c ≠ σ c) : False := by
  obtain ⟨a,ha⟩ := square_moves σ (roots_of_contraction H σ inv hw) hs hs' hc
  exact ha (inv a).symm

/-- Obtain the projection inside the joint ring itself. For the Gaussian
application, supply the local arithmetic hypothesis on its field quotients.
The chosen element w is a small ratio exchanged with its inverse. -/
theorem forced_pair {R : Type u} [CommRing R] [StarRing R]
    {K : Type*} [Field K] [CharZero K] [Algebra K R]
    (integral : ∀ x : R, IsIntegral K x)
    {s c w : R} (hs : s^2 = -7) (hs' : star s = s)
    (hc : IsUnit (c-star c)) (hw : star w * w = 1)
    (localRoots : ∀ (L : Type u) [Field L] (π : R →+* L),
      Function.Surjective π → LocalSquares (π w)) :
    ∃ p : R, p*p = p ∧ star p = 1-p := by
  apply (necessity integral).mpr
  rintro ⟨L,_,π,σ,hπ,inv,he⟩
  letI : CharZero L := charZero_of_injective_ringHom (π.comp (algebraMap K R)).injective
  apply field_obstruction (localRoots L π hπ) σ inv (s := π s) (c := π c)
  · rw [he, ← map_mul, hw, map_one]
  · rw [← map_pow, hs, map_neg]
    have h7 : π 7 = 7 := by simpa only [Nat.cast_ofNat] using map_natCast π 7
    rw [h7]
  · rw [he, hs']
  · rw [he, ← sub_ne_zero, ← map_sub]
    exact (hc.map π).ne_zero

#print axioms LocalSquares.large
#print axioms roots_of_contraction
#print axioms field_obstruction
#print axioms forced_pair

end Graviterra.Dual
end
