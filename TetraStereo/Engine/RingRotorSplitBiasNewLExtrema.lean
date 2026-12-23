import TetraStereo.Engine.RingRotorSplitBiasNewLVisit

/-! # Identification of the stopped physical walk and both extremum times -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal Topology
namespace TetraStereo.Engine.RingSaddle.Lattice.Walk

variable {N i n : ℕ}

def observed (j : ℕ) (w : Bits) : State := (scan j w).1

theorem observed_next (j : ℕ) (hj : 1 ≤ j) (w : Bits) :
    let x := observed j w
    let k := trial j (mirror x.2.1 (drop x.1.1 w))
    observed (j+1) w = proceed (x,k) := by
  cases j with
  | zero => omega
  | succ j =>
    simp only [observed,scan,advance,leg,scan_suffix]

theorem observed_ends : ∀ᵐ w ∂stream, ∀ j, 1 ≤ j →
    let x := observed j w
    Ends (toward w x.2.1) j x.1.1 x.1.2.1 := by
  filter_upwards [every_extension] with w h
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      change Ends (toward w (w 0)) 1 1 0
      have h₁ : toward w (w 0) 1 = 1 := by
        cases h' : w 0 <;> simp [toward,position,h',jump]
      have h₀ : toward w (w 0) 0 = 0 := by simp [toward,position]
      refine ⟨by omega,by omega,?_,by intros; omega⟩
      intro u hu
      have : u = 0 := by omega
      subst u
      omega
    | succ j =>
      have hs : 1 ≤ j+1 := by omega
      dsimp only
      rw [observed_next _ hs]
      let x := observed (j+1) w
      let k := trial (j+1) (mirror x.2.1 (drop x.1.1 w))
      exact Ends.extend (w := w) (q := x.2.1) (j := j+1) (b := k.1) (n := k.2)
        (t := x.1.1) (e := x.1.2.1) (ih hs) (h _ hs)

def highTime (s : State) : ℕ := if s.2.1 then s.1.1 else s.1.2.1
def lowTime (s : State) : ℕ := if s.2.1 then s.1.2.1 else s.1.1

theorem high_time (s : State) : high s = (highTime s : ℝ) := by
  simp [high,highTime,finish,earlier]

structure Stopped (j : ℕ) (w : Bits) (s : State) : Prop where
  width : position w (highTime s) - position w (lowTime s) = (j:ℤ)
  prior : s.1.2.1 < s.1.1
  first_range : ∀ u < s.1.1, ∀ v < s.1.1, position w u - position w v < (j:ℤ)
  bounds : ∀ u ≤ s.1.1, position w (lowTime s) ≤ position w u ∧
    position w u ≤ position w (highTime s)
  first_high : ∀ u < highTime s, position w u < position w (highTime s)
  first_low : ∀ u < lowTime s, position w (lowTime s) < position w u

theorem Ends.stopped {w : Bits} {j : ℕ} {s : State}
    (h : Ends (toward w s.2.1) j s.1.1 s.1.2.1) : Stopped j w s := by
  obtain ⟨hp,hw,hs,he⟩ := h
  have hcl (u : ℕ) (hu : u ≤ s.1.1) :
      toward w s.2.1 s.1.2.1 ≤ toward w s.2.1 u ∧
        toward w s.2.1 u ≤ toward w s.2.1 s.1.1 := by
    rcases hu.eq_or_lt with rfl | h'
    · omega
    exact ⟨(hs u h').1,(hs u h').2.le⟩
  cases hq : s.2.1 <;> simp only [toward,hq,Bool.false_eq_true,↓reduceIte] at hw hs he hcl
  · constructor
    · simp [highTime,lowTime,hq]; omega
    · exact hp
    · intro u hu v hv
      have := hs u hu
      have := hs v hv
      omega
    · intro u hu
      have := hcl u hu
      simp [highTime,lowTime,hq]
      omega
    · simp [highTime,hq]
      intro u hu
      have := he u hu
      omega
    · simp [lowTime,hq]
      intro u hu
      have := hs u hu
      omega
  constructor
  · simpa [highTime,lowTime,hq] using hw
  · exact hp
  · intro u hu v hv
    have := hs u hu
    have := hs v hv
    omega
  · simpa [highTime,lowTime,hq] using hcl
  · simp [highTime,hq]
    exact fun u hu => (hs u hu).2
  · simpa [lowTime,hq] using he

theorem physical_identification :
    (∀ᵐ w ∂stream, ∀ j, 1 ≤ j → Stopped j w (observed j w)) ∧
    ∀ j, 1 ≤ j → stream.map (observed j) = oriented j := by
  refine ⟨?_,fun _ hj => (physical_law hj).1⟩
  filter_upwards [observed_ends] with w hw
  exact fun j hj => Ends.stopped (hw j hj)

assert_kernel_only observed_next
assert_kernel_only high_time
assert_kernel_only physical_identification
end TetraStereo.Engine.RingSaddle.Lattice.Walk
