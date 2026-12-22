import TetraStereo.Engine.RingRotorSplitStorageSupply

/-! # Keeping each recorded value unchanged within its safe margin -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Split.Storage
open GaussianBound

namespace Device
variable {ι : Type*} [Fintype ι] (D : Device ι)
variable {p q : Record ι} {z : Kicks ι} {n : ℕ}

def offset (p q : Record ι) (j : ι × ℕ) :=
  if D.grid j.2 then 0 else (p j.2 j.1 - q j.2 j.1)/(2 * D.radius j.2)

omit [Fintype ι] in
lemma single (i : ι) (hr : 0 < D.radius n) (hg : D.safe p z n)
    (hx : |p n i - q n i| < D.radius n / 2)
    (hz : z (i,n) ∈ Ioo (-(1/2):ℝ) (1/2)) :
    D.offset p q (i,n) + z (i,n) ∈ Ioo (-(1/2):ℝ) (1/2) ∧
    D.reading n i (p n i) (z (i,n)) =
      D.reading n i (q n i) (D.offset p q (i,n) + z (i,n)) := by
  by_cases h : D.grid n = true
  · simp only [offset,h,if_true,zero_add,reading,if_neg hr.ne']
    refine ⟨hz,?_⟩
    rw [safe,if_pos h] at hg
    have he : |q n i - nearest (D.origin n i) (D.radius n) (p n i)| < D.radius n := by
      have he := abs_sub_le (q n i) (p n i) (nearest (D.origin n i) (D.radius n) (p n i))
      rw [abs_sub_comm (q n i) (p n i)] at he
      linarith [hg i]
    exact (nearest_of_inner hr he).symm
  · rw [safe,if_neg h] at hg
    simp only [offset,if_neg h,reading,if_neg hr.ne']
    constructor
    · have hv : |(p n i - q n i)/(2*D.radius n)| < 1/4 := by
        rw [abs_div,abs_of_pos (by positivity : 0 < 2*D.radius n),div_lt_iff₀ (by positivity)]
        linarith
      obtain ⟨ha,hb⟩ := abs_lt.mp hv
      obtain ⟨hc,hd⟩ := hg i
      exact ⟨by linarith,by linarith⟩
    · field_simp
      ring

theorem unchanged {J : Finset ℕ}
    (hr : ∀ j ∈ J, 0 < D.radius j)
    (hd : ∀ j ∈ J, ‖p j - q j‖ < D.radius j / 2)
    (he : ∀ j ∉ J, p j = q j)
    {P : Record ι → Prop} (hp : ∀ᵐ y ∂draws ι, P (D.sensor.report (q,y))) :
    ∀ᵐ z ∂draws ι, (∀ j ∈ J, D.safe p z j) → P (D.sensor.report (p,z)) := by
  let E := (Finset.univ : Finset ι) ×ˢ J
  filter_upwards [interior_draws, adjust_errors E (D.offset p q) hp] with z hz hz' hg
  have hh (n) (hn : n ∈ J) (i : ι) := D.single (q := q) i (hr n hn) (hg n hn)
    (by simpa using (pi_norm_lt_iff (half_pos (hr n hn))).mp (hd n hn) i) (hz n i)
  obtain ⟨y,hy,h₁,h₂⟩ := hz' (fun j hj => (hh j.2 (Finset.mem_product.mp hj).2 j.1).1)
  have hrp : D.sensor.report (p,z) = D.sensor.report (q,y) := by
    funext n i
    by_cases hn : n ∈ J
    · simp only [sensor,h₁ (i,n) (by simp [E,hn])]
      exact (hh n hn i).2
    · simp only [sensor,h₂ (i,n) (by simp [E,hn]),he n hn]
  rwa [hrp]

assert_kernel_only single
assert_kernel_only unchanged

end Device
end TetraStereo.Engine.RingSaddle.Split.Storage
