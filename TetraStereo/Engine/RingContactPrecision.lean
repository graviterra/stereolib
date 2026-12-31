import TetraStereo.Engine.RingContactTriple

/-!
# How close is the reference contact to excluding a mixture?

The upper moment bound is equivalent to a lower distance bound. Its
sharp threshold already occurs on the K3 to Schmidt-minor segment.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactPrecision
open RingStrychnineWindow RingStrychnine RingProtonSignal RingGeometryScreen RingContactTriple
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

def slope := (reference k3-reference minor)/(diagnostic minor-diagnostic k3)
def part := (low-diagnostic k3)/(diagnostic minor-diagnostic k3)
def peak := (1-part)*reference k3+part*reference minor

theorem inputs :
    0 < part ∧ part < 1 ∧ 0 < slope ∧
    (1-part)*diagnostic k3 + part*diagnostic minor = low ∧ low ≤ high ∧
    rate (2320153^2) < peak ∧ peak < rate (2320152^2) ∧
    rate (2321000^2) < peak ∧ peak < refHi ∧
    14747/1000000 < part ∧ part < 14748/1000000 := by decide +kernel

def belowLine (g : Geometry) : Prop :=
  reference g + slope * diagnostic g ≤ peak + slope * low

theorem supporting :
    belowLine k1 ∧ belowLine k3 ∧ belowLine major ∧ belowLine k2 ∧ belowLine minor := by
  unfold belowLine
  decide +kernel

theorem max_ref {x y z u v : ℝ} (w : simplex x y z u v) (h : longOK x y z u v) :
    mean reference x y z u v ≤ (peak : ℝ) := by
  have one (g : Geometry) (t : ℝ) (ht : 0 ≤ t) (e : belowLine g) :
      t*((reference g : ℝ) + (slope : ℝ)*diagnostic g) ≤ t*((peak : ℝ) + (slope : ℝ)*low) :=
    mul_le_mul_of_nonneg_left (by unfold belowLine at e; exact_mod_cast e) ht
  obtain ⟨hx,hy,hz,hu,hv,total⟩ := w
  obtain ⟨a,b,c,d,e⟩ := supporting
  have pos : (0:ℝ) < slope := by exact_mod_cast inputs.2.2.1
  unfold longOK band mean at h
  unfold mean
  linarith only [mul_le_mul_of_nonneg_left h.1 pos.le,one k1 x hx a,one k3 y hy b,
    one major z hz c,one k2 u hu d,one minor v hv e,
    congrArg (fun r => r*((peak : ℝ)+(slope : ℝ)*low)) total]

theorem attained :
    ∃ x y z u v, simplex x y z u v ∧ longOK x y z u v ∧
      mean reference x y z u v = (peak : ℝ) := by
  obtain ⟨p,q,_,a,b,_⟩ := inputs
  have lo : (0:ℝ) ≤ part := by exact_mod_cast p.le
  have hi : (part:ℝ) ≤ 1 := by exact_mod_cast q.le
  refine ⟨0,1-part,0,0,part,⟨le_rfl,sub_nonneg.mpr hi,le_rfl,le_rfl,lo,by ring⟩,?_,?_⟩
  · have e : (1-(part : ℝ))*diagnostic k3+(part : ℝ)*diagnostic minor = (low : ℝ) := by
      exact_mod_cast a
    have g : (low : ℝ) ≤ high := by exact_mod_cast b
    simpa [longOK,band,mean,e] using g
  · simp only [mean,zero_mul,zero_add,add_zero]
    unfold peak
    push_cast
    rfl

/-- With the lower moment limit fixed, the upper one is redundant
on the entire feasible set exactly at and above peak. -/
theorem threshold (m : ℝ) :
    (∀ x y z u v, simplex x y z u v → longOK x y z u v →
      (refLo : ℝ) ≤ mean reference x y z u v ∧ mean reference x y z u v ≤ m) ↔
    (peak : ℝ) ≤ m := by
  constructor
  · intro h
    obtain ⟨x,y,z,u,v,w,l,e⟩ := attained
    exact e.ge.trans (h x y z u v w l).2
  · intro h x y z u v w l
    exact ⟨(redundant w l).1,(max_ref w l).trans h⟩

assert_kernel_only inputs
assert_kernel_only supporting
assert_kernel_only max_ref
assert_kernel_only attained
assert_kernel_only threshold
end
end TetraStereo.Engine.RingContactPrecision
