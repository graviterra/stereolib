import TetraStereo.Engine.RingStrychnineWindow

/-!
# Two redundant bands at the reported strychnine error estimates

Treat each estimate in Sternberg and Witter, supplementary Table S3,
as a hard symmetric distance half-width. Two separating lines certify
redundancy of the H22–H23 band given the H11–H23 band on these five rows.
-/
set_option autoImplicit false
namespace TetraStereo.Engine.RingContactTriple
open RingStrychnineWindow RingStrychnine RingProtonSignal RingGeometryScreen
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def refLo := rate (2420000^2)
def refHi := rate (2320000^2)
def refOK := band reference refLo refHi

def lines (g : Geometry) : Prop :=
  21000 ≤ 4*reference g + diagnostic g ∧
  500*reference g + 91*diagnostic g ≤ 3241000

theorem certificates :
    (lines k1 ∧ lines k3 ∧ lines major ∧ lines k2 ∧ lines minor) ∧
    4*refLo + high < 21000 ∧ 3241000 < 500*refHi + 91*low := by
  unfold lines
  decide +kernel

theorem redundant {x y z u v : ℝ} (w : simplex x y z u v) (h : longOK x y z u v) :
    refOK x y z u v := by
  have one (g : Geometry) (t : ℝ) (ht : 0 ≤ t) (e : lines g) :
      t*21000 ≤ t*(4*(reference g : ℝ) + diagnostic g) ∧
      t*(500*(reference g : ℝ) + 91*diagnostic g) ≤ t*3241000 := by
    exact ⟨mul_le_mul_of_nonneg_left (by exact_mod_cast e.1) ht,
      mul_le_mul_of_nonneg_left (by exact_mod_cast e.2) ht⟩
  obtain ⟨hx,hy,hz,hu,hv,total⟩ := w
  obtain ⟨⟨a,b,c,d,e⟩,f,k⟩ := certificates
  have r : 4*(refLo : ℝ)+high < 21000 := by exact_mod_cast f
  have s : 3241000 < 500*(refHi : ℝ)+91*low := by exact_mod_cast k
  unfold refOK band mean
  unfold longOK band mean at h
  constructor <;> linarith only [r,s,total,h,one k1 x hx a,one k3 y hy b,one major z hz c,
    one k2 u hu d,one minor v hv e]

theorem unchanged {x y z u v : ℝ} (w : simplex x y z u v) :
    longOK x y z u v ↔ longOK x y z u v ∧ shortOK x y z u v ∧ refOK x y z u v :=
  ⟨fun h => ⟨h,automatic w,redundant w h⟩,And.left⟩

theorem all_three (p : ℝ) :
    (∃ x y z u v, simplex x y z u v ∧ u+v=p ∧
      longOK x y z u v ∧ shortOK x y z u v ∧ refOK x y z u v) ↔
    (first : ℝ) ≤ p ∧ p ≤ (last : ℝ) := by
  rw [← window]
  constructor
  · rintro ⟨x,y,z,u,v,w,e,l,s,_⟩
    exact ⟨x,y,z,u,v,w,e,s,l⟩
  · rintro ⟨x,y,z,u,v,w,e,_,l⟩
    exact ⟨x,y,z,u,v,w,e,(unchanged w).mp l⟩

assert_kernel_only certificates
assert_kernel_only redundant
assert_kernel_only unchanged
assert_kernel_only all_three
end
end TetraStereo.Engine.RingContactTriple
