import TetraStereo.Gaussian.HatArithmeticThresholds

/-!
# Graviterra — finite generation inside a proposed unary generating set

For any set of vectors the unary scalar hull is the weak cut at the
supremum of its heights, with empty supremum zero. A nonempty source
contains a finite generating subset exactly when its supremum is
attained. Every positive strict cut supplies a failure of finite
character even though its hull has a single generator in the ambient
space.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)
  (P Q : Set (Unit → Space S))

local instance (priority := high) scalarAttainment : Module (Center S) (Space S) := action S

def levels (P : Set (Unit → Space S)) : Set ℝ :=
  {r | r = 0 ∨ ∃ x ∈ P, height (x ()) = r}

def peak (P : Set (Unit → Space S)) := sSup (levels P)

include d hn

lemma upper : 0 ≤ peak P ∧ peak P ≤ 1 ∧ ∀ x ∈ P, height (x ()) ≤ peak P := by
  have h : ∀ r ∈ levels P, r ≤ 1 := by
    rintro _ (rfl|⟨x,_,rfl⟩)
    · exact zero_le_one
    exact (heights d hn _).2
  have hb : BddAbove (levels P) := ⟨1,h⟩
  exact ⟨le_csSup hb (Or.inl rfl),csSup_le ⟨0,Or.inl rfl⟩ h,
    fun x hx => le_csSup hb (Or.inr ⟨x,hx,rfl⟩)⟩

omit d hn in
lemma peak_le {r : ℝ} (hr : 0 ≤ r) (h : ∀ x ∈ P, height (x ()) ≤ r) : peak P ≤ r := by
  apply csSup_le (show (levels P).Nonempty from ⟨0,Or.inl rfl⟩)
  rintro _ (rfl|⟨x,hx,rfl⟩)
  · exact hr
  exact h x hx

theorem unary_hull_peak : Hull (Center S) P = weak S (peak P) := by
  ext y
  constructor
  · intro hy
    have h := upper d hn P
    obtain ⟨a,ha⟩ := full_interval d hn _ h.1 h.2.1
    have he : row y (fun _ : Unit => a) = 0 := by
      apply hy
      intro x hx
      have hx' : a • x () = 0 := (test_height d hn _ a).mpr ((h.2.2 x hx).trans_eq ha.symm)
      simpa [row] using hx'
    have e : a • y () = 0 := by simpa [row] using he
    exact ((test_height d hn _ a).mp e).trans_eq ha
  intro hy b hb
  have h : peak P ≤ (valuation d hn).v (b ()) := by
    apply peak_le _ ((valuation d hn).bounds _).1
    intro x hx
    have hx' : b () • x () = 0 := by simpa [row] using hb x hx
    exact (test_height d hn _ _).mp hx'
  have e : b () • y () = 0 :=
    (test_height d hn _ _).mpr ((show height (y ()) ≤ peak P from hy).trans h)
  simpa [row] using e

theorem equal_peaks : Hull (Center S) P = Hull (Center S) Q ↔ peak P = peak Q := by
  rw [unary_hull_peak d hn P,unary_hull_peak d hn Q]
  refine ⟨fun h => ?_,fun h => by rw [h]⟩
  obtain ⟨x,hx,_⟩ := realize_height d hn (upper d hn P).1 (upper d hn P).2.1
  obtain ⟨y,hy,_⟩ := realize_height d hn (upper d hn Q).1 (upper d hn Q).2.1
  exact le_antisymm (hx.symm.trans_le (h.subset (show x ∈ weak S (peak P) from hx.le)))
    (hy.symm.trans_le (h.symm.subset (show y ∈ weak S (peak Q) from hy.le)))

theorem finite_generators (hne : P.Nonempty) :
    (∃ F : Finset (Unit → Space S), (F : Set (Unit → Space S)) ⊆ P ∧
      Hull (Center S) (F : Set (Unit → Space S)) = Hull (Center S) P) ↔
        ∃ x ∈ P, height (x ()) = peak P := by
  constructor
  · rintro ⟨F,hF,e⟩
    have h := (equal_peaks d hn _ _).mp e
    suffices v : ∃ x ∈ P, peak (F : Set (Unit → Space S)) ≤ height (x ()) by
      obtain ⟨x,hx,hl⟩ := v
      exact ⟨x,hx,le_antisymm ((upper d hn P).2.2 x hx) (h.symm.trans_le hl)⟩
    rcases F.eq_empty_or_nonempty with rfl|hs
    · obtain ⟨x,hx⟩ := hne
      exact ⟨x,hx,peak_le _ (heights d hn _).1 (fun y hy => (Finset.notMem_empty y hy).elim)⟩
    obtain ⟨x,hx,hm⟩ := F.exists_max_image (fun x => height (x ())) hs
    exact ⟨x,hF hx,peak_le _ (heights d hn _).1 (fun y hy => hm y hy)⟩
  rintro ⟨x,hx,he⟩
  refine ⟨{x},by simpa using hx,?_⟩
  apply (equal_peaks d hn _ _).mpr
  rw [Finset.coe_singleton,← he]
  exact le_antisymm (peak_le _ (heights d hn _).1 (by rintro _ rfl; exact le_rfl))
    ((upper d hn _).2.2 _ rfl)

theorem strict_peak {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    peak (strict S r) = r := by
  refine le_antisymm (peak_le _ hr.le (fun x hx => (show height (x ()) < r from hx).le)) ?_
  let t := peak (strict S r)
  by_contra! h
  have e : t < r := h
  have b : 0 ≤ t := (upper d hn _).1
  have m : (t+r)/2 < r := by linarith
  obtain ⟨x,hx,_⟩ := realize_height d hn (show 0 ≤ (t+r)/2 by linarith) (m.le.trans hr')
  have hx' : height (x ()) ≤ t := (upper d hn _).2.2 x (hx.trans_lt m)
  linarith only [hx,hx',e]

theorem not_finitary {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ y ∈ Hull (Center S) (strict S r), ∀ F : Finset (Unit → Space S),
      (F : Set (Unit → Space S)) ⊆ strict S r → y ∉ Hull (Center S) (F : Set (Unit → Space S)) := by
  obtain ⟨x,hx,_⟩ := realize_height d hn hr.le hr'
  rw [unary_hull_peak d hn,strict_peak d hn hr hr']
  refine ⟨x,hx.le,fun F hF => ?_⟩
  rw [unary_hull_peak d hn]
  suffices e : peak (F : Set (Unit → Space S)) < r from
    fun h => e.not_ge (hx.symm.trans_le h)
  rcases F.eq_empty_or_nonempty with rfl|hs
  · exact (peak_le _ le_rfl (fun y hy => (Finset.notMem_empty y hy).elim)).trans_lt hr
  obtain ⟨y,hy,hm⟩ := F.exists_max_image (fun x => height (x ())) hs
  exact (peak_le _ (heights d hn (y ())).1 (fun z hz => hm z hz)).trans_lt (hF hy)

#print axioms unary_hull_peak
#print axioms equal_peaks
#print axioms finite_generators
#print axioms strict_peak
#print axioms not_finitary

end Graviterra.Hat.Arithmetic.Vectors
