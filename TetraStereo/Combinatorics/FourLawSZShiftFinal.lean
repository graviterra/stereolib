import TetraStereo.Combinatorics.FourLawSZShiftAnchors
import Mathlib.FieldTheory.Finite.Basic

/-! Integer count interfaces for the shifted tests. -/
namespace TetraStereo.Four.Midpoint
open Finset
open scoped Classical
noncomputable section

variable {p : ℕ} [Fact p.Prime] {X Y : Finset (ZMod p)} {n : ℕ}
variable {R : Type*} [CommRing R] [IsDomain R]

def SixCounts (X Y : Finset (ZMod p)) : Prop :=
  ∀ Q : Six (ZMod p) → Prop, (∀ a u, u ≠ 0 → ∀ z, Q (act a u z) ↔ Q z) →
    ((tuples X).filter Q).card = ((tuples Y).filter Q).card

def PairCounts (X Y : Finset (ZMod p)) : Prop :=
  ∀ d, ((X ×ˢ X).filter (fun z => z.1-z.2 = d)).card =
    ((Y ×ˢ Y).filter (fun z => z.1-z.2 = d)).card

omit [IsDomain R] [Fact p.Prime] in
theorem SixCounts.data (h : SixCounts X Y) : SixData X Y R := by
  intro W inv
  let T := (tuples X).image W ∪ (tuples Y).image W
  have hx : ∀ i ∈ tuples X, W i ∈ T := fun _ hi => mem_union_left _ (mem_image_of_mem W hi)
  have hy : ∀ i ∈ tuples Y, W i ∈ T := fun _ hi => mem_union_right _ (mem_image_of_mem W hi)
  have eq (t : R) := h (fun z => W z = t) (fun a u hu z => by simp only [inv a u hu z])
  have sx := sum_fiberwise_of_maps_to' hx (fun r => r)
  have sy := sum_fiberwise_of_maps_to' hy (fun r => r)
  simp only [sum_const,nsmul_eq_mul,eq] at sx sy
  exact sx.symm.trans sy

omit [IsDomain R] in
theorem PairCounts.detectors (h : PairCounts X Y) (w : ZMod p → R) :
    detector X w = detector Y w := by
  have law (Z : Finset (ZMod p)) :
      detector Z w = ∑ d, (((Z ×ˢ Z).filter (fun z => z.1-z.2 = d)).card : R)*w d := by
    have l := sum_fiberwise_of_maps_to' (g := fun z : ZMod p × ZMod p => z.1-z.2)
      (s := Z ×ˢ Z) (t := univ) (fun _ _ => mem_univ _) w
    simpa only [detector,sum_product,sum_const,nsmul_eq_mul] using l.symm
  rw [law,law]
  exact sum_congr rfl fun d _ => by rw [h d]

structure Centered (X Y : Finset (ZMod p)) : Prop where
  two : (2:ZMod p) ≠ 0
  size : X.card = Y.card
  bound : 2 * X.card < p
  nonempty : 0 < X.card
  cx : ∑ a ∈ X, a = 0
  cy : ∑ a ∈ Y, a = 0

theorem PairCounts.aligned (h : PairCounts X Y) (a : Centered X Y) : Aligned X Y := by
  refine ⟨a.two,a.size,a.bound,a.nonempty,a.cx,a.cy,?_⟩
  funext i
  exact h.detectors (fun t => t^i)

/-- A fully modular sufficient test for the character hypothesis. -/
theorem active_mod {m : ℕ} (b : B X m ≠ 0) (bal : p-1 ∣ n+m) :
    Active X (RingHom.id (ZMod p)) n := by
  refine ⟨fun t => t^n, fun t => t^m, fun _ => rfl, fun t u _ => mul_pow t u n,
    fun t u _ => mul_pow t u m, ?_, b⟩
  intro u hu
  obtain ⟨m,eq⟩ := bal
  rw [← pow_add,eq,pow_mul,ZMod.pow_card_sub_one_eq_one hu,one_pow]

theorem by_counts (ρ : R →+* ZMod p)
    (tie : SixCounts X Y) (pairs : PairCounts X Y) (center : Centered X Y)
    (two : B X 2 ≠ 0) (four : B X 4 ≠ 0)
    (six : Active X ρ 6) (eight : Active X ρ 8)
    (cover : ∀ n, Even n → 10 ≤ n → n ≤ 2*X.card → ¬Active X ρ n →
      Active X ρ (n+2) ∧ Active X ρ (n+4)) : X = Y ∨ X = refl Y :=
  recover_six ρ tie.data pairs.detectors (pairs.aligned center) two four six eight cover

theorem by_anchors (ρ : R →+* ZMod p)
    (tie : SixCounts X Y) (pairs : PairCounts X Y) (center : Centered X Y)
    (proof : ∀ n, Even n → 6 ≤ n → n ≤ 2*X.card →
      ¬Active X ρ n → Closure X (Active X ρ) (n-2)) : X = Y ∨ X = refl Y :=
  recover_anchors (pairs.aligned center)
    (fun _ => transfer ρ tie.data pairs.detectors) proof

/-- Only frequencies fixed by the common dilation can host a gap. -/
theorem by_symmetry (ρ : R →+* ZMod p)
    (tie : SixCounts X Y) (pairs : PairCounts X Y) (center : Centered X Y)
    {u : ZMod p} (nu : u ≠ 0) (ns : u^2 ≠ 1)
    (sx : dilate u X = X) (sy : dilate u Y = Y)
    (proof : ∀ n, Even n → 6 ≤ n → n ≤ 2*X.card → u^n = 1 →
      ∃ i, B X i ≠ 0 ∧ Active X ρ (n+i)) : X = Y ∨ X = refl Y := by
  have a := pairs.aligned center
  by_contra! bad
  obtain ⟨Z,hz,r,j,g⟩ := a.gap bad.1 bad.2
  have ev : Even (r+j+2) := (g.evenU.add g.evenV).add (by decide)
  have := g.low
  have := g.order
  have := g.high
  have d : D X (r+j)-D Y (r+j) ≠ 0 := by
    have h := g.firstD.2
    rcases hz with e|e
    · rw [e] at h;exact h
    · rw [e,D_refl] at h;exact h
  have scalar : u^(r+j+2) = 1 := by
    apply mul_right_cancel₀ d
    rw [mul_sub, ← (scale nu sx (r+j)).2.2, ← (scale nu sy (r+j)).2.2, one_mul]
  obtain ⟨i,bi,vi⟩ := proof _ ev (by omega) (by omega) scalar
  exact d (sub_eq_zero.mpr (shift_sym a nu ns sx sy bi
    (transfer ρ tie.data pairs.detectors vi)))

assert_kernel_only by_counts
assert_kernel_only by_anchors
assert_kernel_only by_symmetry
assert_kernel_only active_mod
#print axioms by_counts
#print axioms by_anchors
#print axioms by_symmetry

end
end TetraStereo.Four.Midpoint
