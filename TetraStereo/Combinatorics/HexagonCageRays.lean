import TetraStereo.Combinatorics.HexagonCageCap

/-!
# Exact rational enumeration of the two remaining valences

In the scaled orthogonal axes both solutions are rational. An improper
change of axes can interchange them, leaving the set of tips unchanged.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonFrame HexagonHydrogen
open scoped InnerProductSpace

def cross (a b : P) : P :=
  (a.2.1*b.2.2-a.2.2*b.2.1,a.2.2*b.1-a.1*b.2.2,a.1*b.2.1-a.2.1*b.1)

def ray (a b : P) : P := (1/2:ℚ) • (cross a b - (a+b))

def missingRay (a b : P) (side : Bool) : P :=
  if side then ray a b else -(a+b+ray a b)

theorem ray_dot (a b : P) (ha : dot a a = 1) (hb : dot b b = 1) (hc : dot a b = -1/3) :
    dot (ray a b) (ray a b) = 1 ∧ dot a (ray a b) = -1/3 ∧ dot b (ray a b) = -1/3 := by
  have norm : dot (ray a b) (ray a b) =
      (3*(dot a a * dot b b - dot a b ^ 2) + dot a a + dot b b + 2*dot a b)/4 := by
    simp [dot,ray,cross]; ring
  have left : dot a (ray a b) = -(dot a a + dot a b)/2 := by
    simp [dot,ray,cross]; ring
  have right : dot b (ray a b) = -(dot b b + dot a b)/2 := by
    simp [dot,ray,cross]; ring
  rw [norm,left,right,ha,hb,hc]
  norm_num

def Directions (a b : P) := dot a a = 1 ∧ dot b b = 1 ∧ dot a b = -1/3

instance (a b : P) : Decidable (Directions a b) := by unfold Directions; infer_instance

theorem ray_iff (f : Axes) (a b : P) (r : V) :
    Tetra (f.act a) (f.act b) r ↔
      Directions a b ∧ ∃ side, f.act (missingRay a b side) = r := by
  have frame : Directions a b → Tetra (f.act a) (f.act b) (f.act (ray a b)) := by
    rintro ⟨ha,hb,hc⟩
    obtain ⟨hd,he,hg⟩ := ray_dot a b ha hb hc
    constructor <;> simp only [f.act_sq,f.act_dot,ha,hb,hc,hd,he,hg] <;> norm_num
  have eq : f.act (missingRay a b false) =
      fourth (f.act a) (f.act b) (f.act (ray a b)) := by
    simp [missingRay,fourth,f.act_neg,f.act_add]
  constructor
  · intro h
    have hd : Directions a b := by
      obtain ⟨ha,hb,_,hc,_,_⟩ := h
      rw [f.act_sq] at ha hb
      rw [f.act_dot] at hc
      refine ⟨by exact_mod_cast ha,by exact_mod_cast hb,?_⟩
      apply Rat.cast_injective (α := ℝ); push_cast; exact hc
    refine ⟨hd,?_⟩
    rcases (frame hd).complete h with he|he
    · exact ⟨true,he.symm⟩
    exact ⟨false,eq.trans he.symm⟩
  rintro ⟨hd,side,rfl⟩
  cases side
  · rw [eq]; exact (frame hd).fourth
  exact frame hd

variable {I : Type}

abbrev Index (I : Type) := I × I × Bool

def direction (q : I → P) (i : I) (k : Index I) : P :=
  missingRay (q k.1-q i) (q k.2.1-q i) k.2.2

def OpenRay (q : I → P) (i : I) (k : Index I) : Prop :=
  Directions (q k.1-q i) (q k.2.1-q i) ∧ ∀ l, q l ≠ q i + direction q i k

instance [Fintype I] (q : I → P) (i : I) (k : Index I) : Decidable (OpenRay q i k) := by
  unfold OpenRay
  infer_instance

theorem open_iff (q : I → P) (f : Axes) (o : V) (i : I) (r : V) :
    Missing (pose f o q) i r ↔ ∃ k, OpenRay q i k ∧ f.act (direction q i k) = r := by
  have he (k : Index I) (l : I) :
      pose f o q l = pose f o q i + f.act (direction q i k) ↔ q l = q i + direction q i k := by
    unfold pose
    rw [add_assoc,← f.act_add,add_right_inj,f.injective.eq_iff]
  constructor
  · rintro ⟨⟨j,k,h⟩,hn⟩
    rw [pose_sub,pose_sub,ray_iff] at h
    obtain ⟨hd,b,rfl⟩ := h
    exact ⟨(j,k,b),⟨hd,fun l hh => hn l ((he (j,k,b) l).mpr hh)⟩,rfl⟩
  rintro ⟨k,⟨hd,hn⟩,rfl⟩
  refine ⟨⟨k.1,k.2.1,?_⟩,fun l hh => hn l ((he k l).mp hh)⟩
  rw [pose_sub,pose_sub,ray_iff]
  exact ⟨hd,k.2.2,rfl⟩

assert_kernel_only ray_iff
assert_kernel_only open_iff

end TetraStereo.Combinatorics.HexagonCage
