import TetraStereo.Combinatorics.UniversalBinaryStressRational
import TetraStereo.Combinatorics.UniversalBinaryStability

/-!
# Exact local certificates for robust angles on any ring network

Choose three rational multipliers per incident bond pair, independently.
Each certificate is valid for every allowable displacement, so all hold
in a common drawing despite arbitrary overlaps. Conversely, any failing
pair supplies a global perturbation by leaving all other sites fixed.
This equivalence concerns independent closed balls of site displacement.
It does not require that a perturbation preserve the original edge lengths.
-/

namespace TetraStereo.Combinatorics.Universal.Binary.Stress
open HexagonStrip Packing
open scoped InnerProductSpace

variable {I : Type} {G : Net I} {p e : I → V} {r : ℝ}

def BendProofs (G : Net I) (p : I → V) (r : ℝ) :=
  ∀ i j k, G.edge i j → G.edge i k → j ≠ k →
    ∃ a b c : ℚ, Pass (p j-p i) (p k-p i) r a b c

theorem BendProofs.obtuse (h : BendProofs G p r) (he : ∀ i, ‖e i‖ ≤ r) :
    G.Obtuse (p+e) := by
  intro i j k x y ne
  obtain ⟨_,_,_,m⟩ := h i j k x y ne
  simp only [Pi.add_apply]
  rw [show p j+e j-(p i+e i) = p j-p i+e j-e i by abel,
      show p k+e k-(p i+e i) = p k-p i+e k-e i by abel]
  exact m.stable _ _ _ (he i) (he j) (he k)

theorem robust_iff_rational (hr : 0 ≤ r) :
    Robust G p r ↔ SiteClearance p r ∧ BendProofs G p r := by
  constructor
  · intro h
    refine ⟨(clearance_iff hr).mpr fun x hx => (h x hx).1,?_⟩
    intro i j k a b ne
    exact (stable_iff_rational hr).mp (h.local_stable hr a b ne)
  rintro ⟨c,b⟩ _ he
  exact ⟨c.injective he,b.obtuse he⟩

theorem BendProofs.orders [Fintype I] [DecidableRel G.edge] (h : BendProofs G p r)
    (c : SiteClearance p r) (he : ∀ i, ‖e i‖ ≤ r) :
    Function.Injective (p+e) ∧ G.Obtuse (p+e) ∧ G.EveryHeight (p+e) ∧
      ∃ (d : V) (xs : List I), xs.Nodup ∧ (∀ i, i ∈ xs) ∧
        xs.Pairwise (fun i j => ⟪d,(p+e) j⟫_ℝ < ⟪d,(p+e) i⟫_ℝ) := by
  have n : G.Nonacute (p+e) := fun i j k a b ne => (h.obtuse he i j k a b ne).le
  exact ⟨c.injective he,h.obtuse he,fun _ _ _ _ lt => G.independent_of_height n lt,
    height_order (c.injective he)⟩

assert_kernel_only BendProofs.obtuse
assert_kernel_only robust_iff_rational
assert_kernel_only BendProofs.orders
assert_kernel_only stable_iff_rational
assert_kernel_only stable_iff_verify
assert_kernel_only certificate_exists
assert_kernel_only Certificate.optimal
assert_kernel_only psd_iff
assert_kernel_only stable_iff

end TetraStereo.Combinatorics.Universal.Binary.Stress
