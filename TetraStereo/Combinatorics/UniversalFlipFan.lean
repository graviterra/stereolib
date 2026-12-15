import TetraStereo.Combinatorics.UniversalFlipJoint

/-!
# A fan of tetrahedra sharing the triangular face ABC

The squared distance AB is a single parameter shared by all cells.
Each tip X has its own squared distance CX. There are no tip-to-tip
constraints. For positive parameter values, a tip can be coplanar
only if its CX is maximal among all tips.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonStrip UniversalStereo.Shape
open scoped InnerProductSpace

variable {J : Type*}

def cell (j : J) : Fin 4 → (Fin 3 ⊕ J) :=
  ![Sum.inl 0,Sum.inl 1,Sum.inl 2,Sum.inr j]

def Fits (s k : ℝ) (p : Pose) : Prop :=
  lengths p 0 1 = s ∧ lengths p 0 2 = 1 ∧ lengths p 1 2 = 1 ∧
  lengths p 0 3 = 1 ∧ lengths p 1 3 = 1 ∧ lengths p 2 3 = k

def Model (l L : ℝ) (k : J → ℝ) (p : Fin 3 ⊕ J → V) : Prop :=
  ∃ s ∈ Set.Icc l L, ∀ j, Fits s (k j) (p ∘ cell j)

namespace Fits

variable {s k : ℝ} {p : Pose}

theorem det (h : Fits s k p) : orient p ^ 2 = s*k*(4-s-k)/4 := by
  obtain ⟨ab,ac,bc,ax,bx,cx⟩ := h
  obtain ⟨sym,z⟩ := lengths_clean p
  have eq : (gramOf (lengths p)).det = orient p^2 := gramOf_det p
  rw [← eq,Matrix.det_fin_three]
  simp [gramOf,z,sym 2 1,sym 3 1,sym 3 2,ab,ac,bc,ax,bx,cx]
  ring

theorem le (h : Fits s k p) (hs : 0 < s) (hk : 0 < k) : s ≤ 4-k := by
  have nn := sq_nonneg (orient p)
  rw [h.det] at nn
  by_contra! bad
  have neg : 4-s-k < 0 := by linarith only [bad]
  exact (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hs hk) neg)
    (by norm_num : (0:ℝ) < 4)).not_ge nn

theorem flat_iff (h : Fits s k p) (hs : 0 < s) (hk : 0 < k) :
    orient p = 0 ↔ s = 4-k := by
  rw [← sq_eq_zero_iff,h.det]
  have pos := mul_pos hs hk
  rw [div_eq_zero_iff,mul_eq_zero]
  simp only [pos.ne',show (4:ℝ) ≠ 0 by norm_num,false_or,or_false]
  constructor <;> intro eq <;> linarith only [eq]

theorem area (h : Fits s k p) : Flip.area p = s * (4-s)/4 := by
  obtain ⟨ab,ac,bc,_⟩ := h
  have x : ‖p 1-p 0‖^2 = s := by rw [norm_sub_rev]; exact ab
  have y : ‖p 2-p 0‖^2 = 1 := by rw [norm_sub_rev]; exact ac
  have z : ⟪p 1-p 0,p 2-p 0⟫_ℝ = s/2 := by
    have e := norm_sub_sq_real (p 1-p 0) (p 2-p 0)
    rw [sub_sub_sub_cancel_right,x,y] at e
    change ‖p 1-p 2‖^2 = 1 at bc
    linarith only [e,bc]
  rw [Flip.area,x,y,z]
  ring

theorem area_pos (h : Fits s k p) (hs : 0 < s) (hk : 0 < k) : 0 < Flip.area p := by
  rw [h.area]
  exact div_pos (mul_pos hs (by linarith only [hk,h.le hs hk])) (by norm_num)

theorem interpolate {s' t : ℝ} {q r : Pose} (hp : Fits s k p) (hq : Fits s' k q)
    (hr : lengths r = blend (lengths p) (lengths q) t) :
    Fits ((1-t)*s+t*s') k r := by
  obtain ⟨a,b,c,d,e,f⟩ := hp
  obtain ⟨a',b',c',d',e',f'⟩ := hq
  simp only [Fits,hr,blend,a,b,c,d,e,f,a',b',c',d',e',f']
  exact ⟨trivial,by ring,by ring,by ring,by ring,by ring⟩

end Fits

theorem Model.maximal {l L : ℝ} {k : J → ℝ} {p : Fin 3 ⊕ J → V}
    (h : Model l L k p) (hl : 0 < l) (hk : ∀ j, 0 < k j) (j : J)
    (flat : orient (p ∘ cell j) = 0) : 4-k j ∈ Set.Icc l L ∧ ∀ i, k i ≤ k j := by
  obtain ⟨s,hs,hf⟩ := h
  have pos := hl.trans_le hs.1
  have eq := ((hf j).flat_iff pos (hk j)).mp flat
  refine ⟨eq ▸ hs,fun i => ?_⟩
  linarith only [eq,(hf i).le pos (hk i)]

assert_kernel_only Fits.det
assert_kernel_only Fits.le
assert_kernel_only Fits.flat_iff
assert_kernel_only Fits.area
assert_kernel_only Fits.area_pos
assert_kernel_only Fits.interpolate
assert_kernel_only Model.maximal

end TetraStereo.Combinatorics.Universal.Flip.Fan
