import TetraStereo.Gaussian.HatArithmeticHull

/-!
# Graviterra — the scalar-reconstructible unary labels form an interval

In arity one the whole family of scalar equations reduces to a single
equation. Its solution space has the given label's rank and is also the
image of a complementary scalar. For each rank there is exactly one such
predicate. All statements concern arithmetic labels on the function model.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Filter Function Set Extension

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

theorem kernel_le {a b : Center S}
    (h : (valuation d hn).v a ≤ (valuation d hn).v b) :
    {x | a.val x = 0} ⊆ {x | b.val x = 0} := by
  obtain ⟨c,hc⟩ := detect d hn a b h
  intro x hx
  rw [hc,mul_comm]
  exact (congrArg c.val (show a.val x = 0 from hx)).trans (map_zero _)

theorem kernel_at {P : Set (Space S)} (hp : Hat.Single P) (h : LinearInvariant P) :
    ∃ a : Center S, P = {x | a.val x = 0} ∧ (valuation d hn).v a = weight P := by
  let w := valuation d hn
  let A := {a : Center S | ∀ x ∈ P, a.val x = 0}
  let T := w.v '' A
  have ht : T.Nonempty := ⟨_,0,fun _ _ => rfl,rfl⟩
  have hlo : ∀ x ∈ T, 0 ≤ x := by rintro _ ⟨a,_,rfl⟩; exact (w.bounds a).1
  have hb : BddBelow T := ⟨0,hlo⟩
  have hle : sInf T ≤ 1 := (csInf_le hb (show w.v 0 ∈ T from
    ⟨0,fun _ _ => rfl,rfl⟩)).trans (w.bounds _).2
  obtain ⟨b,hb'⟩ := full_interval d hn _ (le_csInf ht hlo) hle
  have hk : {x | b.val x = 0} ⊆ P := by
    intro x hx
    apply unary_hull d hn hp h
    intro a ha
    have he : w.v b ≤ w.v a := hb'.trans_le (csInf_le hb ⟨a,ha,rfl⟩)
    exact kernel_le d hn he hx
  have hr : weight P ≤ sInf T := by
    apply le_csInf ht
    rintro _ ⟨a,ha,rfl⟩
    have hs : P ⊆ {x | a.val x = 0} := fun _ hx => ha _ hx
    have hd := scalar_data d hn a
    change weight P ≤ (valuation d hn).v a
    rw [← hd.2.2]
    rcases eq_or_ne P {x | a.val x = 0} with e|e
    · rw [e]
    exact (un_strict hp hd.2.1 hs e).le
  have he : P = {x | b.val x = 0} := by
    by_contra ne
    have hl := un_strict (scalar_data d hn b).2.1 hp hk (Ne.symm ne)
    rw [(scalar_data d hn b).2.2,hb'] at hl
    exact hl.not_ge hr
  exact ⟨b,he,by rw [he,(scalar_data d hn b).2.2]⟩

include d hn in
theorem unary {P : Set (Space S)} (hp : Hat.Single P) :
    (LinearInvariant P ↔ ∃ a : Center S, P = {x | a.val x = 0}) ∧
    (LinearInvariant P ↔ ∃ b : Center S, P = range b.val) := by
  have complement (a : Center S) : ∃ b : Center S, range a.val = {x | b.val x = 0} ∧
      range b.val = {x | a.val x = 0} := by
    let w := valuation d hn
    obtain ⟨b,hb⟩ := full_interval d hn (1-w.v a) (sub_nonneg.mpr (w.bounds a).2)
      (sub_le_self _ (w.bounds a).1)
    have hv : w.v b + w.v a = 1 := by
      change w.v b = 1 - w.v a at hb
      rw [hb,sub_add_cancel]
    exact ⟨b,image_kernel d hn a b ((add_comm _ _).trans hv),image_kernel d hn b a hv⟩
  have he : LinearInvariant P ↔ ∃ a : Center S, P = {x | a.val x = 0} :=
    ⟨fun hi => (kernel_at d hn hp hi).imp fun _ hh => hh.1,by
      rintro ⟨a,rfl⟩
      exact kernel_invariant a⟩
  refine ⟨he,he.trans ⟨?_,?_⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := complement a
    exact ⟨b,ha.trans hb.symm⟩
  rintro ⟨a,ha⟩
  obtain ⟨b,hb,_⟩ := complement a
  exact ⟨b,ha.trans hb⟩

include d hn in
theorem interval {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    ∃! P : Set (Space S), Hat.Single P ∧ LinearInvariant P ∧ weight P = r := by
  obtain ⟨a,ha⟩ := full_interval d hn r hr hr'
  have hd := scalar_data d hn a
  refine ⟨_,⟨hd.2.1,kernel_invariant a,hd.2.2.trans ha⟩,?_⟩
  rintro Q ⟨hq,hi,he⟩
  obtain ⟨b,hb,hv⟩ := kernel_at d hn hq hi
  have e := (hv.trans he).trans ha.symm
  exact hb.trans (Set.Subset.antisymm (kernel_le d hn e.le) (kernel_le d hn e.ge))

#print axioms kernel_le
#print axioms kernel_at
#print axioms unary
#print axioms interval

end Graviterra.Hat.Arithmetic.Vectors
