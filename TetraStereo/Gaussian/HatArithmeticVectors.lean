import TetraStereo.Gaussian.HatArithmeticRows
import TetraStereo.Gaussian.HatArithmeticIdeals

/-!
# Graviterra — the arithmetic function space is injective over its center

The kernel of a scalar of complementary valuation is the literal image
of the given scalar. This supplies single-equation solvability. Pairwise
compatible scalar equations are nested cosets of distinguished kernels,
so the original compactness theorem solves them simultaneously.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Function Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

def action (S : System) [Module ℚ (Space S)] : Module (Center S) (Space S) :=
  Module.compHom (Space S) (core (preservers S)).subtype

theorem scalar_data (a : Center S) :
    Hat.Single (range a.val) ∧ Hat.Single {x | a.val x = 0} ∧
      weight {x | a.val x = 0} = (valuation d hn).v a := by
  have ha := represent d hn a
  obtain ⟨j,b,hj,hb⟩ := ha
  let B : Operators S := fun n => (b n : AddMonoid.End (S.V n))
  have ht : HasGraph a.val := (represent d hn a).named d
  have hs := slow_bijective d hj
  have he : a.val ∘ scalarSeq S (digits j) = ⇑(liftEnd S B) := funext (right_clear ht hb)
  have hr : range a.val = range (liftEnd S B) :=
    (hs.2.range_comp a.val).symm.trans (congrArg range he)
  have hk : {x | a.val x = 0} = {x | liftEnd S B x = 0} := by
    ext x
    change a.val x = 0 ↔ scalarSeq S b x = 0
    rw [← hb]
    exact ⟨fun h => by rw [h,map_zero],fun h => hs.1 (h.trans (map_zero _).symm)⟩
  refine ⟨⟨_,(image_hat S B).trans hr.symm⟩,⟨_,(kernel_hat S B).trans hk.symm⟩,?_⟩
  change _ = 1 - weight (range a.val)
  rw [hr,hk]
  exact eq_sub_of_add_eq ((add_comm _ _).trans (operator_nullity S B))

theorem image_kernel (a b : Center S)
    (h : (valuation d hn).v a + (valuation d hn).v b = 1) :
    range a.val = {x | b.val x = 0} := by
  have he : b*a = 0 := ((valuation d hn).annihilator _ _).mpr
    (by rw [add_comm]; exact h.ge)
  have hs : range a.val ⊆ {x | b.val x = 0} := by
    rintro _ ⟨y,rfl⟩
    exact LinearMap.congr_fun (congrArg (fun c : Center S => c.val) he) y
  by_contra hn'
  have hl := un_strict (scalar_data d hn a).1 (scalar_data d hn b).2.1 hs hn'
  rw [(scalar_data d hn b).2.2] at hl
  change 1 - weight (range a.val) + (valuation d hn).v b = 1 at h
  linarith only [hl,h]

theorem propagate {a b : Center S} {x y : Space S} (h : a ∣ b)
    (hc : ∃ t, a.val t = x ∧ b.val t = y) :
    ∀ z, a.val z = x → b.val z = y := by
  obtain ⟨c,hc'⟩ := h
  obtain ⟨t,ht,ht'⟩ := hc
  intro z hz
  rw [← ht',hc',mul_comm]
  exact congrArg c.val (hz.trans ht.symm)

include d hn in
theorem equations {ι : Type} (a : ι → Center S) (b : ι → Space S)
    (h : ∀ i j, ∃ t, (a i).val t = b i ∧ (a j).val t = b j) :
    ∃ t, ∀ i, (a i).val t = b i := by
  rcases isEmpty_or_nonempty ι with hι|hι
  · exact ⟨0,fun i => (hι.false i).elim⟩
  let F := fun i => {t | (a i).val t = b i}
  have hne (i) : (F i).Nonempty := (h i i).imp fun _ h' => h'.1
  apply compact S F hne
  · intro i
    refine ⟨⟨_,(scalar_data d hn (a i)).2.1⟩,?_⟩
    intro u hu v
    change (a i).val u = b i at hu
    change (a i).val v = b i ↔ (a i).val (v-u) = 0
    rw [map_sub,hu,sub_eq_zero]
  intro i j
  rcases le_total ((valuation d hn).v (a i)) ((valuation d hn).v (a j)) with e|e
  · exact ⟨i,fun z hz => ⟨hz,propagate (detect d hn _ _ e) (h i j) z hz⟩⟩
  exact ⟨j,fun z hz => ⟨propagate (detect d hn _ _ e) (h j i) z hz,hz⟩⟩

include d hn in
theorem tests :
    letI := action S
    Tests (Center S) (Space S) := by
  letI := action S
  let w := valuation d hn
  refine ⟨fun a b => (le_total (w.v a) (w.v b)).imp (detect d hn a b) (detect d hn b a),
    ?_,fun {_} a b => equations d hn a b⟩
  intro a x hx
  obtain ⟨b,hb⟩ := full_interval d hn (1 - w.v a) (sub_nonneg.mpr (w.bounds a).2)
    (sub_le_self _ (w.bounds a).1)
  have hv : w.v a + w.v b = 1 := by
    change w.v b = 1 - w.v a at hb
    rw [add_comm,hb,sub_add_cancel]
  have he : b*a = 0 := (w.annihilator _ _).mpr (by rw [add_comm]; exact hv.ge)
  exact (image_kernel d hn a b hv).symm.subset (show b.val x = 0 from hx b he)

include d hn in
theorem injective_vectors :
    letI := action S
    Extends (Center S) (Space S) := by
  letI := action S
  have ht : Tests (Center S) (Space S) := tests d hn
  change Extends (Center S) (Space S)
  exact ht.injective_module

#print axioms scalar_data
#print axioms image_kernel
#print axioms equations
#print axioms tests
#print axioms injective_vectors

end Graviterra.Hat.Arithmetic.Vectors
