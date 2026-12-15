import TetraStereo.Combinatorics.UniversalGuardTurn

/-!
# When an extra uncertain bend restores rational detection

A fixed rational tilt can leave only an irrational failure. Give the
tilt any interval of positive width. A failure in a sufficiently local
rectangle with rational length endpoints now forces a rational pair.
-/
noncomputable section
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Filter Set
open scoped Topology

def critical (r : ℝ) := (1-r^2)/(2*r)

theorem critical_iff {r t : ℝ} (p : 0 < r) :
    critical r = t ↔ r^2 + 2*t*r = 1 := by
  rw [critical,div_eq_iff (by positivity)]
  constructor <;> intro h <;> linarith

theorem falls {x y : ℝ} (p : 0 < x) (l : x < y) : critical y < critical x := by
  have h := p.trans l
  rw [critical,critical,div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [show 0 < (y-x)*(1+x*y) from mul_pos (sub_pos.mpr l) (by positivity)]

theorem detect {a b : ℚ} {u v r : ℝ} (p : 0 < (a:ℝ)) (width : u < v)
    (h : r ∈ Icc (a:ℝ) (b:ℝ)) (hit : critical r ∈ Icc u v) :
    ∃ x ∈ Icc a b, ∃ y : ℚ, (y:ℝ) ∈ Icc u v ∧ (x:ℝ)^2+2*y*x = 1 := by
  have positive := p.trans_le h.1
  suffices ∃ x : ℚ, (x:ℝ) ∈ Icc (a:ℝ) (b:ℝ) ∧ critical x ∈ Icc u v by
    obtain ⟨x,hx,g⟩ := this
    have e : (((1-x^2)/(2*x) : ℚ) : ℝ) = critical x := by simp [critical]
    exact ⟨x,⟨Rat.cast_le.mp hx.1,Rat.cast_le.mp hx.2⟩,(1-x^2)/(2*x),
      e.symm ▸ g,(critical_iff (p.trans_le hx.1)).mp e.symm⟩
  rcases h.1.eq_or_lt with e|lo
  · exact ⟨a,e.symm ▸ h,by rwa [e]⟩
  rcases h.2.eq_or_lt with e|hi
  · exact ⟨b,e ▸ h,by rwa [← e]⟩
  have c : ContinuousAt critical r := by
    unfold critical
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  rcases lt_or_ge (critical r) v with l|l
  · have good := (c.eventually (gt_mem_nhds l)).and (lt_mem_nhds lo)
    obtain ⟨i,j,⟨il,rj⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp good
    obtain ⟨x,hx,hx'⟩ := exists_rat_btwn il
    obtain ⟨k,ax⟩ := sub (show (x:ℝ) ∈ Ioo i j from ⟨hx,hx'.trans rj⟩)
    exact ⟨x,⟨ax.le,(hx'.trans hi).le⟩,hit.1.trans (falls (p.trans ax) hx').le,k.le⟩
  have good := (c.eventually (lt_mem_nhds (width.trans_le l))).and (gt_mem_nhds hi)
  obtain ⟨i,j,⟨il,rj⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp good
  obtain ⟨x,hx,hx'⟩ := exists_rat_btwn rj
  obtain ⟨k,xb⟩ := sub (show (x:ℝ) ∈ Ioo i j from ⟨il.trans hx,hx'⟩)
  exact ⟨x,⟨(lo.trans hx).le,xb.le⟩,k.le,(falls positive hx).le.trans hit.2⟩

theorem rectangles {H : Pose → Prop} (ok : ∀ᶠ p in 𝓝 cube, H p) :
    ∃ U ∈ 𝓝 origin, ∀ (a b : ℚ) (u v : ℝ), u < v →
      Icc (a:ℝ) (b:ℝ) ×ˢ Icc u v ⊆ U →
      ((∀ r ∈ Icc (a:ℝ) (b:ℝ), ∀ t ∈ Icc u v, ∃ p, H p ∧ Full p r t) ↔
      ∀ x ∈ Icc a b, ∀ y : ℚ, (y:ℝ) ∈ Icc u v → ∃ p, H p ∧ Full p x y) := by
  let U := {z : Input | 0 < z.1 ∧ (z.1^2+2*z.2*z.1 ≠ 1 → ∃ p, H p ∧ Full p z.1 z.2)}
  have mem : U ∈ 𝓝 origin := by
    have pos : ∀ᶠ z : Input in 𝓝 origin, 0 < z.1 :=
      continuous_fst.continuousAt.eventually (lt_mem_nhds (by norm_num [origin] : 0 < origin.1))
    filter_upwards [pos,nearby ok] with z a g
    exact ⟨a,fun e => ⟨_,g.1,g.2.2 e⟩⟩
  refine ⟨U,mem,fun a b u v width sub => ⟨?_,?_⟩⟩
  · exact fun all _ hx _ hy => all _ ⟨Rat.cast_le.mpr hx.1,Rat.cast_le.mpr hx.2⟩ _ hy
  intro samples r hr t ht
  have p := (sub (show ((a:ℝ),t) ∈ Icc (a:ℝ) (b:ℝ) ×ˢ Icc u v from
    ⟨⟨le_rfl,hr.1.trans hr.2⟩,ht⟩)).1
  apply (sub (show (r,t) ∈ Icc (a:ℝ) (b:ℝ) ×ˢ Icc u v from ⟨hr,ht⟩)).2
  intro e
  obtain ⟨x,hx,y,hy,bad⟩ := detect p width hr (by rwa [(critical_iff (p.trans_le hr.1)).mpr e])
  obtain ⟨_,_,f⟩ := samples x hx y hy
  exact necessary f bad

assert_kernel_only critical_iff
assert_kernel_only falls
assert_kernel_only detect
assert_kernel_only rectangles
end TetraStereo.Combinatorics.Universal.Guard.Bridge
