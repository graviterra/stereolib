import TetraStereo.Combinatorics.FourLawRURecovery
import TetraStereo.Combinatorics.FourLawZFamily

/-! A two-edge midpoint test for actual parity readings. All tests refer only
to the reference. Indices for U and entry are HALF of the even exponents. -/
namespace TetraStereo.Four.Completion
open Finset Law Law.Spectral Law.Spectral.Select Law.Spectral.Binary
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {x y : ZMod p → Bool}

/-- At a zero of the pair moment the cross term can read the other
midpoint even when that midpoint's second moment is unknown. -/
def Anchor (x : ZMod p → Bool) (i : ℕ) : Prop :=
  U (ones x) i 0 = 0 ∧ V (ones x) i ≠ 0 ∧ Visible x 1 i 0

def Spans (x : ZMod p → Bool) (r : ℕ) : Prop :=
  Anchor x r ∧ Visible x 1 r r ∧ ∀ j ≤ (p-1)/2,
    ∃ i, Anchor x i ∧ Visible x 1 i r ∧ Visible x 1 i j

theorem read_edge (hp : Odd p) (tie : Tie6 x y) (align : Aligned x y)
    {i j : ℕ} (hi : Anchor x i) (edge : Visible x 1 i j) :
    V (ones x) i * V (ones x) j = V (ones y) i * V (ones y) j := by
  apply mul_left_cancel₀ (MirrorBits.nonzero_two hp)
  rw [outer, outer, ← align i, ← align j, ← align 0, hi.1, recover tie align edge,
      recover tie align hi.2.2]
  ring

theorem span_sign (hp : Odd p) (tie : Tie6 x y) (align : Aligned x y)
    {r : ℕ} (test : Spans x r) :
    ∃ t : ZMod p, t^2 = 1 ∧ ∀ j ≤ (p-1)/2, V (ones x) j = t * V (ones y) j := by
  obtain ⟨root,loop,cover⟩ := test
  have e := read_edge hp tie align root loop
  rw [← sq,← sq,sq_eq_sq_iff_eq_or_eq_neg] at e
  obtain ⟨t,ht,hr⟩ : ∃ t : ZMod p, t^2 = 1 ∧ V (ones x) r = t * V (ones y) r := by
    rcases e with h|h
    · exact ⟨1,one_pow _,by simpa using h⟩
    exact ⟨-1,by ring,by simpa using h⟩
  have spread {u v : ℕ} (nu : V (ones x) u ≠ 0)
      (eu : V (ones x) u = t * V (ones y) u)
      (eg : V (ones x) u * V (ones x) v = V (ones y) u * V (ones y) v) :
      V (ones x) v = t * V (ones y) v := by
    apply mul_left_cancel₀ nu
    rw [eg,eu]
    linear_combination -(V (ones y) u * V (ones y) v) * ht
  refine ⟨t,ht,fun j hj => ?_⟩
  obtain ⟨i,hi,link,edge⟩ := cover j hj
  have ei := read_edge hp tie align hi link
  rw [mul_comm, mul_comm (V (ones y) i)] at ei
  exact spread hi.2.1 (spread root.2.1 hr ei) (read_edge hp tie align hi edge)

/-- Transfer a common sign on the centered first moments to the word itself. -/
theorem sign_view (hp : Odd p) (tie : Tie6 x y) (align : Aligned x y)
    (nz : M (ones x) 0 ≠ 0) {t : ZMod p} (ht : t^2 = 1)
    (h : ∀ i ≤ (p-1)/2, V (ones x) i = t * V (ones y) i) : x ∈ views y := by
  have two := MirrorBits.nonzero_two hp
  have size : M (ones x) 0 = M (ones y) 0 := by
    have w := tie.same
    rw [wt_card,wt_card,Nat.cast_inj] at w
    rw [zero_M,zero_M,w]
  have m : U (ones x) 0 0 ≠ 0 := by rw [mass]; exact pow_ne_zero _ nz
  let c := (U (ones x) 0 1 - t * U (ones y) 0 1) / (2 * U (ones x) 0 0)
  have ce : c * (2 * U (ones x) 0 0) = U (ones x) 0 1 - t * U (ones y) 0 1 :=
    div_mul_cancel₀ _ (mul_ne_zero two m)
  apply image_view (ht := ht) (c := c)
  apply sets_equal
  have moments : ∀ n ≤ 2*((p-1)/2),
      M (ones x) n = M ((ones y).map (motion ht c)) n := by
    apply powers_equal two _ nz
    · intro i _
      rw [(moved ht c (ones y) i).1,align i]
    · intro i hi
      have q := h i hi
      rw [V,V,← align 0,← align i] at q
      rw [(moved ht c (ones y) i).2,← align i]
      apply mul_left_cancel₀ m
      linear_combination q - U (ones x) i 0 * ce
    · rw [size,zero_M,zero_M,card_map]
  obtain ⟨k,hk⟩ := hp
  exact fun n hn => moments n (by omega)

theorem spans_tie (hp : Odd p) (tie : Tie6 x y)
    (size : M (ones x) 0 ≠ 0) {r : ℕ} (test : Spans x r)
    (shift : ∃ d, profile y = fun u => profile x (d+u)) : x ∈ views y := by
  obtain ⟨d,e⟩ := shift
  obtain ⟨t,h⟩ := normalize_profile tie (-d) (by intro a; simp [e])
  obtain ⟨a,ha,agree⟩ := span_sign hp t h test
  have v := sign_view hp t h size ha agree
  exact Law.cap p x y ((view_eq v _).trans (view_eq (has_view.mpr ⟨0,(-d).toMul,Or.inl rfl⟩) _))

/-- Align the actual pair channels directly from a six-site tie on an odd
prime-power or odd semiprime number of directions modulo reversal. -/
theorem shaped_align (hp : Odd p) (ho : Odd ((p-1)/2))
    (shape : (∃ q a : ℕ, q.Prime ∧ (p-1)/2 = q^a) ∨
             (∃ q l : ℕ, q.Prime ∧ l.Prime ∧ (p-1)/2 = q*l))
    (tie : Tie6 x y) : ∃ d, profile y = fun u => profile x (d+u) := by
  obtain ⟨g,hg⟩ := generator (G := Steps p)
  exact Binary.align hg (profile_rat x) (profile_rat y) (profile_deck tie)
    (fun n hn => Odd.of_dvd_nat ho (pair_period hp n hn)) (shaped (pair_period hp) shape)

theorem spans_six (hp : Odd p) (ho : Odd ((p-1)/2))
    (shape : (∃ q a : ℕ, q.Prime ∧ (p-1)/2 = q^a) ∨
             (∃ q l : ℕ, q.Prime ∧ l.Prime ∧ (p-1)/2 = q*l))
    (size : M (ones x) 0 ≠ 0) {r : ℕ} (test : Spans x r) (y : ZMod p → Bool) :
    parityCounts 6 x = parityCounts 6 y ↔ x ∈ views y := by
  have finish {z : ZMod p → Bool} (t : Tie6 x z) : x ∈ views z :=
    spans_tie hp t size test (shaped_align hp ho shape t)
  rw [one_arity (by decide) (by decide)]
  refine ⟨fun eq => ?_,fun u => view_eq u 6⟩
  rcases wt_layer (project_scans (by decide : 2 ≤ 6) eq.symm) with e|e
  · exact finish ⟨e,no_tie hp _,eq⟩
  have fy : flip y ∈ views y := by
    apply has_view.mpr
    refine ⟨0,1,Or.inr ?_⟩
    funext i
    simp [flip,step]
  have f := finish (z := flip y) ⟨e,no_tie hp _,eq.trans (view_eq fy 6).symm⟩
  exact Law.cap p x y ((view_eq f _).trans (view_eq fy _))

assert_kernel_only read_edge
assert_kernel_only span_sign
assert_kernel_only sign_view
assert_kernel_only spans_tie
assert_kernel_only shaped_align
assert_kernel_only spans_six
#print axioms spans_six
end
end TetraStereo.Four.Completion
