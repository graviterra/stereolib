import TetraStereo.Replication.GraphEdges

/-!
# Splitting a two-way edge with integer residual allowances

An integer strict win can have residual below one when the losses
are fractional. Retaining the cell denominators gives the smaller
residuals needed for a split into two integral orientations.
-/
noncomputable section
namespace Replication.GraphMargin

def Ration (q : ℕ) (l k u v : ℝ) : Prop :=
  ∃ s : Shape.Cell (budget q), l*s.a = s.b ∧ k*s.d = s.c ∧ 1 ≤ u*s.a ∧ 1 ≤ v*s.d

theorem Ration.swap {q : ℕ} {l k u v : ℝ} (h : Ration q l k u v) :
    Ration q k l v u := by
  obtain ⟨s,hl,hk,hu,hv⟩ := h
  have le := s.left
  have ri := s.right
  have out := s.outside
  simp only [budget, one_mul] at le ri out
  exact ⟨⟨s.d,s.c,s.b,s.a,s.hd,s.ha,by rw [mul_comm, s.det, mul_comm s.b],
    by simp only [budget, one_mul]; omega, by simp only [budget, one_mul]; omega,
    by simp only [budget, one_mul]; omega⟩,hk,hl,hv,hu⟩

theorem ration_pure (q : ℕ) : Ration q q 0 1 1 := by
  refine ⟨⟨1,q,0,1,by decide,by decide,by simp,?_,?_,?_⟩,
    by simp,by simp,by simp,by simp⟩ <;> simp only [budget, one_mul] <;> omega

private theorem ration_one {a b c d l k x y u v p r Q : ℝ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hd : 1 ≤ d) (hdet : a*d = b*c+1)
    (hl : l*a = b) (hk : k*d = c) (hu : 1 ≤ u*a) (hv : 1 ≤ v*d)
    (hx : u+l*y ≤ x) (hy : v+k*x ≤ y) (hp : p = b+d-1) (hr : 0 ≤ r)
    (hq : Q ≤ p+r) :
    1+y-v-k*x ≤ x ∧ p*Q*(1+y-v-k*x) ≤ (p+r)*(x-(1+x-u-l*y)) := by
  have inv : x = a*d*(x-l*y) + b*d*(y-k*x) := by
    linear_combination -x*hdet + (b*x)*hk + (d*y)*hl
  have hp' : 1 ≤ p := by linarith
  have hp0 := zero_le_one.trans hp'
  have had : 1 ≤ a*d := one_le_mul_of_one_le_of_one_le ha hd
  have hbd : p ≤ b*d := by
    linarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr hd)]
  have ud := mul_le_mul_of_nonneg_right hu (zero_le_one.trans hd)
  have vb := mul_le_mul_of_nonneg_right hv (zero_le_one.trans hb)
  have ex := mul_le_mul_of_nonneg_right had (show 0 ≤ x-l*y-u by linarith)
  have ey := mul_le_mul_of_nonneg_right hbd (show 0 ≤ y-k*x-v by linarith)
  have lower : (1+x-u-l*y) + p*(1+y-v-k*x) ≤ x := by linarith
  have fy : 0 ≤ 1+y-v-k*x := by linarith
  constructor
  · linarith [le_mul_of_one_le_left fy hp']
  · calc
      _ = Q * (p*(1+y-v-k*x)) := by ring
      _ ≤ (p+r) * (p*(1+y-v-k*x)) :=
        mul_le_mul_of_nonneg_right hq (mul_nonneg hp0 fy)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (add_nonneg hp0 hr)

theorem ration_prices {a : ℕ} {l k x y u v : ℝ} (h : Ration a l k u v)
    (hl : 0 < l) (hk : 0 < k) (hx : u+l*y ≤ x) (hy : v+k*x ≤ y) :
    ∃ p r : ℝ, 0 < p ∧ 0 < r ∧
      (1+y-v-k*x ≤ x ∧ p*a*(1+y-v-k*x) ≤ (p+r)*(x-(1+x-u-l*y))) ∧
      (1+x-u-l*y ≤ y ∧ r*a*(1+x-u-l*y) ≤ (r+p)*(y-(1+y-v-k*x))) := by
  obtain ⟨s,el,ek,hu,hv⟩ := h
  have ha : 1 ≤ (s.a:ℝ) := by exact_mod_cast (show 1 ≤ s.a from s.ha)
  have hd : 1 ≤ (s.d:ℝ) := by exact_mod_cast (show 1 ≤ s.d from s.hd)
  have hb : 1 ≤ (s.b:ℝ) := by
    have pos : 0 < (s.b:ℝ) := by rw [← el]; exact mul_pos hl (zero_lt_one.trans_le ha)
    have hn : 0 < s.b := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ s.b from hn)
  have hc : 1 ≤ (s.c:ℝ) := by
    have pos : 0 < (s.c:ℝ) := by rw [← ek]; exact mul_pos hk (zero_lt_one.trans_le hd)
    have hn : 0 < s.c := by exact_mod_cast pos
    exact_mod_cast (show 1 ≤ s.c from hn)
  let p : ℝ := (s.b:ℝ)+s.d-1
  let r : ℝ := (s.c:ℝ)+s.a-1
  have hp : 0 < p := by unfold p; linarith
  have hr : 0 < r := by unfold r; linarith
  have det : (s.a:ℝ)*s.d = (s.b:ℝ)*s.c+1 := by exact_mod_cast s.det
  have hq : (a:ℝ) ≤ p+r := by
    have out := s.outside
    simp only [budget, one_mul] at out
    have z : (a:ℝ)+2 ≤ s.a+(s.b:ℝ)+(s.c+(s.d:ℝ)) := by
      exact_mod_cast (show a+2 ≤ s.a+s.b+(s.c+s.d) by omega)
    unfold p r
    linarith
  refine ⟨p,r,hp,hr,?_,?_⟩
  · exact ration_one ha hb hd det el ek hu hv hx hy rfl hr.le hq
  · exact ration_one hd hc ha (by linarith) ek el hv hu hy hx rfl hp.le (by linarith)

#print axioms Ration.swap
#print axioms ration_pure
#print axioms ration_prices
end Replication.GraphMargin
