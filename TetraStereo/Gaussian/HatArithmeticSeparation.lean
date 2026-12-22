import TetraStereo.Gaussian.HatArithmeticThresholds

/-!
# Graviterra — sharp separation of the two vector metrics

The entropy closure of a strict height cut includes its entire weak
boundary. In the support metric a generic boundary vector is instead at
the full boundary rank from every element of the strict cut. The proof
uses nilpotence of one scalar depending on the lower vector.
-/

noncomputable section
namespace Graviterra.Hat.Arithmetic.Vectors

open Set Filter Function

variable {S : System} [Module ℚ (Space S)] {N : ℕ → ℕ}
  (d : Dyadic S N) (hn : Tendsto N (along S) atTop)

include d hn

lemma image_height (a : Center S) :
    range a.val = {x | height x ≤ 1 - (valuation d hn).v a} := by
  let w := valuation d hn
  obtain ⟨b,hb⟩ := full_interval d hn (1-w.v a) (sub_nonneg.mpr (w.bounds _).2)
    (sub_le_self _ (w.bounds _).1)
  have e : w.v a + w.v b = 1 := by rw [add_comm,hb,sub_add_cancel]
  rw [image_kernel d hn a b e]
  ext x
  exact (test_height d hn x b).trans (by rw [hb]; rfl)

lemma lower_factor {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (y : Space S) (hy : height y < r) :
    ∃ b : Center S, IsNilpotent b ∧ ∃ z : Space S, height z ≤ r ∧ y = b.val z := by
  let w := valuation d hn
  obtain ⟨a,ha⟩ := full_interval d hn (1-r) (sub_nonneg.mpr hr') (sub_le_self _ hr.le)
  obtain ⟨b,hb⟩ := full_interval d hn (r-height y) (sub_pos.mpr hy).le
    ((sub_le_self _ (heights d hn y).1).trans hr')
  have he : w.v (b*a) = 1-height y := by
    rw [w.mul,hb,ha,show r-height y+(1-r) = 1-height y by abel,
      min_eq_right (sub_le_self _ (heights d hn y).1)]
  have hm : y ∈ range (b*a).val := by
    rw [image_height d hn]
    change height y ≤ 1 - w.v (b*a)
    rw [he,sub_sub_cancel]
  obtain ⟨z,hz⟩ := hm
  have hp := (image_height d hn a).subset (mem_range_self z)
  change height (a.val z) ≤ 1 - w.v a at hp
  rw [ha,sub_sub_cancel] at hp
  exact ⟨b,(w.nil_iff _).mpr ((w.nonunit _).mpr ((sub_pos.mpr hy).trans_eq hb.symm)),_,hp,hz.symm⟩

omit hn in
lemma nil_cover {I : Type} [Fintype I] (P Q : Label S I) (b : Center S) (hb : IsNilpotent b)
    (cover : ∀ x ∈ hat P, ∃ u ∈ hat Q, ∃ v ∈ hat P, x = u + b.val ∘ v) :
    hat P ⊆ hat Q := by
  have keeps (a : Center S) : EndPreserves (table S) a.val := by
    have h := (core_mem.mp a.property).2
    rw [preservers_commutant,graphs_commutant S d.presented] at h
    intro J _ L hL x hx
    exact h hL x hx
  suffices h : ∀ n : ℕ, (∀ v ∈ hat P, (b^n).val ∘ v ∈ hat Q) → hat P ⊆ hat Q by
    obtain ⟨n,hn⟩ := hb
    apply h n
    intro _ _
    rw [hn]
    exact hat_zero Q
  intro n
  induction n with
  | zero =>
    intro e
    rw [pow_zero] at e
    exact fun x hx => e x hx
  | succ n ih =>
    intro e
    apply ih
    intro x hx
    obtain ⟨u,hu,v,hv,rfl⟩ := cover x hx
    have him : (b^n).val ∘ (u + b.val ∘ v) = (b^n).val ∘ u + (b^(n+1)).val ∘ v := by
      rw [pow_succ]
      exact funext fun i => map_add _ _ _
    rw [him]
    exact hat_add Q (keeps (b^n) (show Named (hat Q) from ⟨Q,rfl⟩) u hu) (e v hv)

theorem support_boundary {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ x ∈ weak S r, height (x ()) = r ∧
      ∀ y ∈ strict S r, dim (support (x-y)) = r := by
  obtain ⟨x,hx,hP⟩ := realize_height d hn hr.le hr'
  let P := support x
  have hp : hat P = weak S r := hP
  have dimP : dim P = r := by
    obtain ⟨L,hL,he⟩ := weak_data d hn hr.le hr'
    exact (dim_eq_hat (hp.trans hL.symm)).trans he
  refine ⟨x,hx.le,hx,fun y hy => ?_⟩
  let Q := support (x-y)
  obtain ⟨b,hb,z,hz,h⟩ := lower_factor d hn hr hr' (y ()) hy
  let t : Unit → Space S := fun _ => z
  have ht : t ∈ hat P := hp.symm.subset hz
  have e : y = b.val ∘ t := by funext i; cases i; exact h
  have le : hat P ⊆ hat Q := by
    apply nil_cover d P Q b hb
    intro w hw
    obtain ⟨T,hT,rfl⟩ := (support_orbit x w).mp hw
    have c : T*b.val = b.val*T := (core_mem.mp b.property).1 T hT
    refine ⟨T ∘ (x-y),hT (show Named (hat Q) from ⟨Q,rfl⟩) _ (support_mem _),
      T ∘ t,hT (show Named (hat P) from ⟨P,rfl⟩) _ ht,?_⟩
    funext i
    change T (x i) = T (x i - y i) + b.val (T (t i))
    have hc : T (b.val (t i)) = b.val (T (t i)) := LinearMap.congr_fun c _
    rw [map_sub,e,Function.comp_apply,hc,sub_add_cancel]
  have ge : hat Q ⊆ hat P := support_le
    (hat_sub P (support_mem x) (hp.symm.subset (show height (y ()) < r from hy).le))
  exact (dim_eq_hat (Set.Subset.antisymm ge le)).trans dimP

#print axioms image_height
#print axioms lower_factor
#print axioms nil_cover
#print axioms support_boundary

end Graviterra.Hat.Arithmetic.Vectors
