import TetraStereo.Combinatorics.UniversalMolClarPhysicalPivots50

/-! # A laboratory supplement at each certified pair

The 39 probability readings use only the designated X sites.
The mask table supplies Z bits in the stored convention.
Any choices of the two X signs per row will work.
-/
namespace TetraStereo.Clar.Physical.Tile
open Finset Quantum Product Patch50 MvPolynomial Function
open scoped Classical
noncomputable section

def testEvent (c z : ℕ) : Stripe.Event Idx :=
  ⟨point c z,grid_point c z,[],by simp,by simp⟩

theorem test_axes (c z : ℕ) : axes (testEvent c z) = bits c := by
  funext i
  cases h : bits c i <;> cases f : bits z i <;> norm_num [axes,testEvent,point,h,f]

def labels (i j : Site) (p : ℕ) (k : Test) :=
  outcome (testEvent (pattern i j) (sampleAt p k))

def basic (i j : Site) (p : ℕ) (k : Test) := effect (setting (xmask i j) (labels i j p k))

variable {i j : Site} {c p : ℕ} {r s : ℕ} {A : Ens (Bits Idx) r} {B : Ens (Bits Idx) s}

theorem pivot_read (ha : Support.Drawn G.edge A) (ma : read A eye = 1)
    (hb : Support.Drawn G.edge B) (mb : read B eye = 1)
    (u : ∀ k, read A (basic i j p k) = read B (basic i j p k)) (k : Test) :
    eval (point (pattern i j) (sampleAt p k)) (portrait A - portrait B) = 0 := by
  let z := sampleAt p k
  let y := point (pattern i j) z
  let w := testEvent (pattern i j) z
  have grid : ∀ l, y l ∈ Clar.grid := grid_point _ _
  have a := event A w
  have b := event B w
  rw [show axes w = xmask i j from (test_axes _ _).trans (at_site i j)] at a b
  have e := Complex.ofReal_injective (a.symm.trans ((u k).trans b))
  change (2:ℝ) ^ _ * Stripe.sample y (portrait A) =
    2 ^ _ * Stripe.sample y (portrait B) at e
  have m := mul_left_cancel₀ (show (2:ℝ) ^ (univ.filter fun l => y l = 0).card ≠ 0 by positivity) e
  rw [map_sub,sub_eq_zero]
  exact ((represented ha ma).re _ grid).symm.trans
    ((congrArg Complex.ofReal m).trans ((represented hb mb).re _ grid))

theorem sufficient (h : certify (pattern i j) p = true) :
    Supplement G.edge (basic i j p) := by
  intro r s A B a ma b mb e u
  have g := subtract_generated (Six.portrait_generated a) (Six.portrait_generated b)
  have z (x) : eval (pt x) (Six.portrait A - Six.portrait B) = 0 := by
    rw [map_sub,Six.portrait_z,Six.portrait_z,e,sub_self]
  obtain ⟨w,f⟩ := kernel_coordinates g z
  rw [portrait_eq,portrait_eq] at f
  have n : ∀ t, w t = 0 := solve h (by rw [←f]; exact pivot_read a ma b mb u)
  apply (tables_iff Patch50.chart a ma b mb).mpr
  rw [←sub_eq_zero,f]
  simp [kernelForm,n]

theorem switch (h : Through 1 A B) (l : i ≠ j) (z : Bits Idx) (a b : Bool) :
    gap A B (xmask i j) (put i j z a b) = 0 ↔ gap A B (xmask i j) z = 0 := by
  have t (x : Bits Idx) (k : Site) (m : xmask i j k = true) (u : Bool) :
      gap A B (xmask i j) (update x k u) = 0 ↔ gap A B (xmask i j) x = 0 := by
    have d := toggle h (a := xmask i j) (xmask_cost l).le x m
    conv_rhs => rw [←update_eq_self k x]
    cases u <;> cases x k <;> simp [d]
  rw [put,t _ j (by simp [xmask]),t _ i (by simp [xmask])]

theorem signed (h : certify (pattern i j) p = true) (l : i ≠ j) (a b : Test → Bool) :
    Supplement G.edge (fun k => effect
      (setting (xmask i j) (put i j (labels i j p k) (a k) (b k)))) := by
  intro r s A B ha ma hb mb e d
  apply sufficient h r s A B ha ma hb mb e
  intro k
  exact sub_eq_zero.mp ((switch ((one ha ma hb mb).mpr e) l _ _ _).mp (sub_eq_zero.mpr (d k)))

theorem selected {i j : Site} (h : certify (pattern i j) p = true) :
    SufficientPair G.edge i j := by
  intro r s A B ha ma hb mb e d
  exact sufficient h r s A B ha ma hb mb e (fun k => d (labels i j p k))

assert_kernel_only pivot_read
assert_kernel_only sufficient
assert_kernel_only signed
assert_kernel_only selected
end
end TetraStereo.Clar.Physical.Tile
