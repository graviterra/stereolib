import TetraStereo.Combinatorics.UniversalMolClarLoopStarRecovery

/-! # Exact marginal thresholds on one star at every disagreement

For any triple of matchings with equal P,Q and P,R compatibility
columns and Q distinct from R, a single star suffices. The
equivalences are within the specified unit-phase family.
-/
namespace TetraStereo.Clar.Star
open Finset Equiv Quantum Inertia Letter
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I] {P Q R : Perm I} {i : I} {u v : ℂ}

theorem Fork.patch_iff (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    partialTrace (prep P Q R u) (patch P Q R i) =
      partialTrace (prep P Q R v) (patch P Q R i) ↔ u = v := by
  constructor
  · intro e
    have h := partial_iff.mp e
    apply (f.pair_iff hu hv).mp
    exact ⟨h _ (by rw [supported];exact subset_insert _ _),
      h _ (by rw [supported];exact Subset.rfl)⟩
  rintro rfl
  rfl

theorem Fork.triple_iff (f : Fork P Q R i) (hu : u * conj u = 1) (hv : v * conj v = 1) :
    partialTrace (prep P Q R u) (triple Q R i) =
      partialTrace (prep P Q R v) (triple Q R i) ↔ u.im = v.im := by
  constructor
  · intro e
    exact (f.xyz_iff hu hv).mp (partial_iff.mp e _ (by rw [supported];exact Subset.rfl))
  · intro e
    exact partial_iff.mpr fun _ h => f.collide.three hu hv e ((card_le_card h).trans f.sizes.1.le)

theorem Coincident.profile (h : Coincident P Q R) (ne : Q ≠ R)
    (hu : u * conj u = 1) (hv : v * conj v = 1) (t : ℕ) :
    UpTo t (prep P Q R u) (prep P Q R v) ↔
      (3 ≤ t → u.im = v.im) ∧ (4 ≤ t → u.re = v.re) := by
  obtain ⟨i,f⟩ := fork_exists h ne
  rw [up_to_iff]
  constructor
  · intro e
    exact ⟨fun k => (f.xyz_iff hu hv).mp (e _ (f.weights.1.trans_le k)),
      fun k => (f.xxzz_iff hu hv).mp (e _ (f.weights.2.trans_le k))⟩
  · rintro ⟨a,b⟩ w k
    by_cases s : t ≤ 2
    · exact h.two hu hv (k.trans s)
    by_cases p : t ≤ 3
    · exact h.three hu hv (a (by omega)) (k.trans p)
    rw [Complex.ext (b (by omega)) (a (by omega))]

def XZ (P Q R : Perm I) (t : ℕ) (u v : ℂ) := ∀ w, Quantum.weight w ≤ t →
  (∀ j, w j ≠ Y) → signal P Q R u w = signal P Q R v w

theorem Coincident.real_profile (h : Coincident P Q R) (ne : Q ≠ R)
    (hu : u * conj u = 1) (hv : v * conj v = 1) (t : ℕ) :
    XZ P Q R t u v ↔ (4 ≤ t → v = u ∨ v = conj u) := by
  obtain ⟨i,f⟩ := fork_exists h ne
  constructor
  · intro e k
    exact (Circle.re_iff hu hv).mp ((f.xxzz_iff hu hv).mp
      (e _ (f.weights.2.trans_le k) (real_word P Q R i)))
  · intro e w hw r
    by_cases s : t ≤ 3
    · exact h.real_three hu hv (hw.trans s) r
    rcases e (by omega) with rfl|rfl
    · rfl
    exact real_conj P Q R u r

theorem Coincident.sharp_order (h : Coincident P Q R) (ne : Q ≠ R) (t : ℕ) :
    (∀ a b : ℂ, a * conj a = 1 → b * conj b = 1 →
      UpTo t (prep P Q R a) (prep P Q R b) → a = b) ↔ 4 ≤ t := by
  constructor
  · intro e
    by_contra bad
    have j := e 1 (-1) (by simp) (by simp) ((h.profile ne (by simp) (by simp) t).mpr
      ⟨fun _ => by simp,fun k => (bad k).elim⟩)
    norm_num at j
  · intro e a b ha hb eq
    obtain ⟨m,r⟩ := (h.profile ne ha hb t).mp eq
    exact Complex.ext (r e) (m (by omega))

assert_kernel_only Fork.patch_iff
assert_kernel_only Fork.triple_iff
assert_kernel_only Coincident.profile
assert_kernel_only Coincident.real_profile
assert_kernel_only Coincident.sharp_order
end
end TetraStereo.Clar.Star
