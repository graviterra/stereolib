import TetraStereo.Combinatorics.UniversalGuardCluster

/-! # A fixed length interval defeats every preassigned finite panel -/
namespace TetraStereo.Combinatorics.Universal.Guard.Bridge
open Filter Set
open scoped Topology

theorem fixed :
    ∃ l : ℚ, 0 < (l:ℝ) ∧ (l:ℝ) < 1 ∧ ∀ᶠ n in atTop,
      exception n ∈ Ioo (l:ℝ) 1 ∧
      ∀ r ∈ Icc (l:ℝ) 1, (Design.possible (code n) (fun _ => r) () ↔ r ≠ exception n) := by
  obtain ⟨U,a,V,b,sub⟩ := mem_nhds_prod_iff.mp
    (nearby (H:=fun _ => True) (Eventually.of_forall fun _ => trivial))
  obtain ⟨x,y,⟨hx,hy⟩,inc⟩ := mem_nhds_iff_exists_Ioo_subset.mp a
  change x < 1 at hx
  change 1 < y at hy
  obtain ⟨l,lo,hi⟩ := exists_rat_btwn (max_lt (by norm_num : (0:ℝ) < 1) hx)
  obtain ⟨pos,xl⟩ := max_lt_iff.mp lo
  refine ⟨l,pos,hi,?_⟩
  filter_upwards [eventually_ge_atTop 20,tilt_zero.eventually b,
    converges.eventually (lt_mem_nhds hi)] with n hn v large
  have mem : exception n ∈ interval n := ⟨(interior hn).1.le,(interior hn).2.le⟩
  refine ⟨⟨large,(interval_bounds hn mem).2⟩,fun r hr => ?_⟩
  have good := sub (show (r,tilt n) ∈ U ×ˢ V from
    ⟨inc ⟨xl.trans_le hr.1,hr.2.trans_lt hy⟩,v⟩)
  have p := pos.trans_le hr.1
  have q := (interval_bounds hn mem).1
  have critical : r^2+2*tilt n*r = 1 ↔ r = exception n := by
    have k := (exception_iff hn mem).mpr rfl
    have z : 0 < r + exception n + 2*tilt n := by linarith [(tilt_bounds hn).1]
    rw [← sub_eq_zero,show r^2+2*tilt n*r-1 =
        (r-exception n)*(r+exception n+2*tilt n) by linarith only [k]]
    simp [z.ne',sub_eq_zero]
  rw [code,possible_iff _ p,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]
  exact ⟨fun ⟨_,f⟩ => mt critical.mpr (necessary f),
    fun ne => ⟨_,good.2.2 (mt critical.mp ne)⟩⟩

theorem escapes : ∃ l : ℚ, 0 < (l:ℝ) ∧ (l:ℝ) < 1 ∧
    ∀ t : Finset ℝ, ∀ᶠ n in atTop,
      (∀ r ∈ Icc (l:ℝ) 1, (r ∈ t ∨ ∃ q : ℚ, (q:ℝ) = r) →
        Design.possible (code n) (fun _ => r) ()) ∧
      ¬ ∀ r ∈ Icc (l:ℝ) 1, Design.possible (code n) (fun _ => r) () := by
  obtain ⟨l,p,u,g⟩ := fixed
  refine ⟨l,p,u,fun t => ?_⟩
  have clear : ∀ᶠ n in atTop, ∀ r ∈ t, r ≠ exception n := by
    rw [eventually_all_finset]
    intro r _
    rcases lt_or_ge r 1 with a|a
    · exact (converges.eventually (lt_mem_nhds a)).mono fun _ h => h.ne
    exact g.mono fun _ h => (h.1.2.trans_le a).ne'
  filter_upwards [eventually_ge_atTop 20,g,clear] with n hn h pass
  have mem : exception n ∈ Icc (l:ℝ) 1 := ⟨h.1.1.le,h.1.2.le⟩
  refine ⟨fun r hr w => (h.2 r hr).mpr ?_,fun all => (h.2 _ mem).mp (all _ mem) rfl⟩
  rcases w with a|⟨q,rfl⟩
  · exact pass _ a
  exact ((irrational hn).ne_rat q).symm

assert_kernel_only fixed
assert_kernel_only escapes
end TetraStereo.Combinatorics.Universal.Guard.Bridge
