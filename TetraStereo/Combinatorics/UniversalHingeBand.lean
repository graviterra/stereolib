import TetraStereo.Combinatorics.UniversalHingeBandBase

/-!
# Eliminating a bend with two individually bounded lengths

A noncollinear intermediate site requires strict triangle inequalities.
The exact endpoint window is open even if both input windows are closed
singletons. A virtual side from an earlier elimination can have slack at
both endpoints. In that case even a collinear witness in the reduced
system gives the strict projected bounds.
-/
namespace TetraStereo.Combinatorics.Universal.Hinge.Window

variable {u v w : Window} {r s d : ℝ}

def series (u v : Window) : Window :=
  opened (max (max (u.lo - v.hi) (v.lo - u.hi)) 0) (u.hi + v.hi)

theorem series_bounds :
    (u.series v).Holds d ↔
      0 < d ∧ (u.lo : ℝ) < v.hi + d ∧ (v.lo : ℝ) < u.hi + d ∧ d < (u.hi : ℝ) + v.hi := by
  rw [series,opened_iff]
  push_cast
  simp only [max_lt_iff]
  constructor
  · rintro ⟨p,⟨⟨a,b⟩,_⟩,c⟩
    exact ⟨p,by linarith,by linarith,c⟩
  rintro ⟨p,a,b,c⟩
  exact ⟨p,⟨⟨by linarith,by linarith⟩,p⟩,c⟩

/-- A valid window can be intersected with strict real bounds without
ever consulting the endpoint flags again. A single available length
is handled separately. -/
theorem inside_iff (h : w.valid = true) {a b : ℝ} :
    (∃ x, w.Holds x ∧ a < x ∧ x < b) ↔
    0 < b ∧ a < b ∧ a < (w.hi : ℝ) ∧ (w.lo : ℝ) < b := by
  constructor
  · rintro ⟨x,hx,ax,xb⟩
    exact ⟨hx.1.trans xb,ax.trans xb,ax.trans_le hx.upper,hx.lower.trans_lt xb⟩
  rintro ⟨pb,ab,ah,lb⟩
  rcases valid_real.mp h with ⟨ph,lh|⟨eq,l,u⟩⟩
  · have span : max (max (w.lo : ℝ) 0) a < min (w.hi : ℝ) b :=
      lt_min (max_lt (max_lt lh ph) ah) (max_lt (max_lt lb pb) ab)
    obtain ⟨x,lx,xh⟩ := exists_between span
    simp only [max_lt_iff] at lx
    simp only [lt_min_iff] at xh
    exact ⟨x,interior lx.1.2 lx.1.1 xh.1,lx.2,xh.2⟩
  exact ⟨w.hi,by simp [Holds,eq,ph,l,u],ah,eq ▸ lb⟩

theorem series_of_strict (hr : u.Holds r) (hs : v.Holds s)
    (h₁ : r < s+d) (h₂ : s < r+d) (h₃ : d < r+s) : (u.series v).Holds d := by
  rw [series_bounds]
  exact ⟨by linarith,by linarith [hr.lower,hs.upper],by linarith [hr.upper,hs.lower],
    by linarith [hr.upper,hs.upper]⟩

theorem series_iff (hu : u.valid = true) (hv : v.valid = true) {d : ℝ} :
    (u.series v).Holds d ↔ ∃ r s : ℝ, u.Holds r ∧ v.Holds s ∧
      r < s+d ∧ s < r+d ∧ d < r+s := by
  refine ⟨fun h => ?_,fun ⟨_,_,hr,hs,a,b,c⟩ => series_of_strict hr hs a b c⟩
  obtain ⟨hd,h₁,h₂,h₃⟩ := series_bounds.mp h
  obtain ⟨_,ok⟩ := valid_iff.mp hv
  have ph := ok.1.trans_le ok.upper
  have lh := ok.lower.trans ok.upper
  obtain ⟨x,hx,hlo,hhi⟩ := (inside_iff hu (a := max ((v.lo : ℝ)-d) (d-v.hi))
      (b := (v.hi : ℝ)+d)).mpr
    ⟨by linarith,max_lt (by linarith) (by linarith),max_lt (by linarith) (by linarith),h₁⟩
  rw [max_lt_iff] at hlo
  obtain ⟨y,hy,yl,yh⟩ := (inside_iff hv (a := max (x-d) (d-x)) (b := x+d)).mpr
    ⟨by linarith [hx.1],max_lt (by linarith) (by linarith [hx.1]),
      max_lt (by linarith) (by linarith [hlo.2]),by linarith [hlo.1]⟩
  rw [max_lt_iff] at yl
  exact ⟨x,y,hx,hy,by linarith [yl.1],yh,by linarith [yl.2]⟩

/-- A weak triangle suffices when one of the two chosen lengths is in
the strict interior of its window. The endpoint labels must be distinct. -/
theorem series_of_slack (hr : u.Holds r) (hs : v.Holds s) (hd : 0 < d)
    (h₁ : r ≤ s+d) (h₂ : s ≤ r+d) (h₃ : d ≤ r+s)
    (slack : ((u.lo : ℝ) < r ∧ r < u.hi) ∨ ((v.lo : ℝ) < s ∧ s < v.hi)) :
    (u.series v).Holds d := by
  rw [series_bounds]
  rcases slack with ⟨a,b⟩|⟨a,b⟩
  · exact ⟨hd,by linarith [hs.upper],by linarith [hs.lower],by linarith [hs.upper]⟩
  exact ⟨hd,by linarith [hr.lower],by linarith [hr.upper],by linarith [hr.upper]⟩

theorem series_of_weak (hr : u.Holds r) (hs : v.Holds s) (hd : 0 < d)
    (h₁ : r ≤ s+d) (h₂ : s ≤ r+d) (h₃ : d ≤ r+s)
    (op : (u.openLo = true ∧ u.openHi = true) ∨ (v.openLo = true ∧ v.openHi = true)) :
    (u.series v).Holds d := by
  apply series_of_slack hr hs hd h₁ h₂ h₃
  rcases op with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl (by simpa [a,b] using hr.2)
  exact Or.inr (by simpa [a,b] using hs.2)

assert_kernel_only series_bounds
assert_kernel_only inside_iff
assert_kernel_only series_of_strict
assert_kernel_only series_iff
assert_kernel_only series_of_slack
assert_kernel_only series_of_weak

#guard !(exactly 0).valid
#guard (closed (-2) (1/3)).valid
#guard !((opened 1 2).meet (closed 2 3)).valid
#guard ((closed 1 2).meet (closed 2 3)).valid
#guard (series (exactly 1) (exactly 2)) == opened 1 3
#guard !(meet (series (exactly 1) (exactly 2)) (exactly 1)).valid
#guard !(meet (series (exactly 1) (exactly 2)) (exactly 3)).valid
#guard (meet (series (exactly 1) (exactly 2)) (exactly 2)).valid

end TetraStereo.Combinatorics.Universal.Hinge.Window
