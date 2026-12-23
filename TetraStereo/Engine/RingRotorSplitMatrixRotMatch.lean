import TetraStereo.Engine.RingRotorSplitMatrixRotRaw

/-! # Matched physical prefixes in actual projected cells -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped InnerProductSpace Topology
namespace TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint

variable {ρ α σ : ℝ} {axis : ℕ → Plane} {a : Plane}
    {S : Model (Fin 2)} {L : Plane →L[ℝ] ℝ} {H : S.Planar ρ α σ axis}
    (J : Joint H a L) {μ : Measure (Bath (Fin 2))} {p b : ℝ}

namespace Panel
variable (D : Panel)

open GaussianBound
open Split.Storage (Class white_volume)
open Split.Storage.Device (putRow put_meas)


open Split.Storage.Device (Match local_translation diagonal match_rows)

def pair (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ) (n : ℕ) (t : ℝ) (x y : Lab) :=
  line H L n (WithLp.toLp 2 x) - line H L n (WithLp.toLp 2 y) = t ∧
    (x = y ∨ ∃ r, x ∈ D.cell n r ∧ y ∈ D.cell n r)

variable {C : ℝ} (F : Regular S C)
include F

theorem pair_match {n : ℕ} {t : ℝ} (h : t ∈ D.differences H L n) :
    Match (white (Fin 2)) (D.pair H L n t) := by
  by_cases ht : t = 0
  · exact diagonal _ fun x => ⟨by rw [sub_self,ht],.inl rfl⟩
  obtain ⟨r,x,y,hx,hy,rfl⟩ := h
  have hp : 0 < D.radius n := by
    rcases (D.nonneg n).eq_or_lt with hz|hz
    · rw [D.zero_box _ _ hz.symm] at hx hy
      exact False.elim (ht (by rw [show x = r from hx,show y = r from hy,sub_self]))
    exact hz
  have hu : IsOpen (D.cell n r.ofLp) := by
    rw [Split.Storage.Device.cell,if_neg hp.ne',if_pos ((D.box_iff hp).mp hx).1]
    exact Metric.isOpen_ball
  intro P Q hP hQ
  obtain ⟨u,v,hu',hv',hu'',hv'',he⟩ :=
    local_translation (raw_lip F n) (raw_anti F n) (raw_onto F n) hu hx hy P Q hP hQ
  refine ⟨u,v,hu',hv',?_,Or.inr ⟨_,hu'',hv''⟩⟩
  simp only [line,← map_sub]
  exact congrArg (fun z => H.inverseRow L (n+1) (WithLp.toLp 2 z)) he

def Reach (H : S.Planar ρ α σ axis) (L : Plane →L[ℝ] ℝ) (m : ℕ) (d : ℝ) :=
  ∃ t : ℕ → ℝ, (∀ n ∈ range m, t n ∈ D.differences H L n) ∧ d = ∑ n ∈ range m, t n

theorem prefix_match (m : ℕ) (x y : Phase (Fin 2))
    (h : D.Reach H L m (L (S.u y)-L (S.u x))) :
    Match W (fun q v =>
      level H L m (state S x m q) = level H L m (state S y m v) ∧
      ∀ n < m, (path q n).ofLp = (path v n).ofLp ∨
        ∃ r, (path q n).ofLp ∈ D.cell n r ∧ (path v n).ofLp ∈ D.cell n r) := by
  obtain ⟨t,ht,he⟩ := h
  intro P Q hP hQ
  obtain ⟨q,v,hq,hv,hh,_⟩ := match_rows (range m) (fun n => D.pair H L n (t n))
    (fun n hn => D.pair_match F (ht n hn)) P Q hP hQ
  refine ⟨q,v,hq,hv,?_,fun n hn => (hh n (mem_range.mpr hn)).2⟩
  have he' : L (S.u y)-L (S.u x) =
      ∑ n ∈ range m, (line H L n (path q n) - line H L n (path v n)) :=
    he.trans (sum_congr rfl fun n hn => (hh n hn).1.symm)
  rw [sum_sub_distrib] at he'
  rw [level_state,level_state]
  linarith

assert_kernel_only pair_match
assert_kernel_only prefix_match
end Panel
end TetraStereo.Engine.RingSaddle.MatrixLaunch.Model.Joint
