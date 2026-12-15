import TetraStereo.Combinatorics.HexagonCageCover
import TetraStereo.Combinatorics.HexagonOrbitFrame

/-!
# Rigid motions of a covered graph

A list of boat choices on a cover distinguishes the labelled realizations
up to all rigid motions. One intrinsic determinant sign distinguishes the
two proper-motion classes inside each such orbit. The determinant uses
only the four labelled sites x, a, b, u in the first source ring.
-/

namespace TetraStereo.Combinatorics.HexagonCage

open HexagonStrip

noncomputable section

namespace Axes

private def qcage : P := (0,2,-2)

/-- Change the orthogonal axes to a basis with the fixed strip Gram matrix,
so the same explicit determinant-coordinate isometry works for both. -/
private def frame (f : Axes) : HexagonOrbit.Frame where
  u := f.act qa
  v := f.act (-qb)
  t := f.act qcage
  uu := by rw [act_sq]; norm_num [dot,qa]
  vv := by rw [act_sq]; norm_num [dot,qb]
  tt := by rw [act_sq]; norm_num [dot,qcage]
  uv := by rw [act_dot]; norm_num [dot,qa,qb]
  ut := by rw [act_dot]; norm_num [dot,qa,qcage]
  vt := by rw [act_dot]; norm_num [dot,qb,qcage]

def carry (f g : Axes) : V ≃ₗᵢ[ℝ] V := f.frame.rotate g.frame

private theorem expand (f : Axes) (p : P) :
    f.act p = f.frame.synth
      ((p.1:ℝ)/2 + (p.2.1:ℝ)/4 + (p.2.2:ℝ)/4)
      (-(p.1:ℝ)/2 + (p.2.1:ℝ)/4 + (p.2.2:ℝ)/4)
      ((p.2.1:ℝ)/4 - (p.2.2:ℝ)/4) := by
  norm_num [HexagonOrbit.Frame.synth,frame,qa,qb,qcage,act]
  module

theorem carry_act (f g : Axes) (p : P) : f.carry g (f.act p) = g.act p := by
  rw [f.expand p, g.expand p]
  exact f.frame.decode_synth g.frame _ _ _

private theorem frame_vol (f : Axes) : f.frame.vol = -8 * det f.x f.y f.z := by
  norm_num [HexagonOrbit.Frame.vol,frame,qa,qb,qcage,act,det]
  ring

theorem carry_proper (f g : Axes) (hs : f.positive = g.positive) (x y z : V) :
    det (f.carry g x) (f.carry g y) (f.carry g z) = det x y z := by
  have he : det f.x f.y f.z = det g.x g.y g.z := by
    refine HexagonOrbit.same_of_sign ?_ hs
    rw [gram,gram,f.xx,f.yy,f.zz,f.xy,f.xz,f.yz,g.xx,g.yy,g.zz,g.xy,g.xz,g.yz]
  apply f.frame.proper g.frame _ x y z
  rw [frame_vol,frame_vol,he]

end Axes

variable {I : Type} {G : I → I → Prop} {t : Plan I}
  {hands hands' : List (Hand I)} {p p' : I → V}

def Congruent (p p' : I → V) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (b : V), ∀ i, R (p i) + b = p' i

def Proper (p p' : I → V) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (b : V), (∀ x y z, det (R x) (R y) (R z) = det x y z) ∧
    ∀ i, R (p i) + b = p' i

def SameBoats (t : Plan I) (p p' : I → V) : Prop :=
  ∀ r ∈ t.rings, boat p r = boat p' r

def seedDet (t : Plan I) (p : I → V) : ℝ :=
  let r := t.first.src
  det (p r.a - p r.x) (p r.b - p r.x) (p r.a - p r.u)

def sense (t : Plan I) (p : I → V) : Bool := decide (0 < seedDet t p)

theorem move_pose (f g : Axes) (o o' : V) (q : I → P) (i : I) :
    f.carry g (pose f o q i) + (o' - f.carry g o) = pose g o' q i := by
  rw [pose,pose,map_add,f.carry_act]
  abel

theorem Congruent.boats (h : Congruent p p') (t : Plan I) : SameBoats t p p' := by
  obtain ⟨R,b,h⟩ := h
  intro r _
  unfold boat
  rw [← h, ← h, add_sub_add_right_eq_sub, ← map_sub, R.norm_map]

theorem Proper.invariant (h : Proper p p') (t : Plan I) :
    SameBoats t p p' ∧ sense t p = sense t p' := by
  obtain ⟨R,b,hR,h⟩ := h
  refine ⟨Congruent.boats ⟨R,b,h⟩ t, ?_⟩
  simp only [sense,seedDet,← h,add_sub_add_right_eq_sub,← map_sub,hR]

theorem Cover.seed_ne (c : Cover G t) (m : Model G hands p) : seedDet t p ≠ 0 := by
  obtain ⟨a,b,d,k⟩ := c.local_form m t.first.src (by simp [Plan.rings])
  have h := k.tetra
  have g := gram a b d
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, h.aa,h.bb,h.cc,h.ab,h.ac,h.bc] at g
  simp only [seedDet,k.A,k.B,k.U,add_sub_cancel_left,add_sub_add_left_eq_sub,sub_sub_cancel]
  intro hz
  rw [hz] at g
  norm_num at g

private theorem seed_pose (t : Plan I) (f : Axes) (o : V) (q : I → P) :
    seedDet t (pose f o q) = det f.x f.y f.z *
     (volume (q t.first.src.a-q t.first.src.x) (q t.first.src.b-q t.first.src.x)
        (q t.first.src.a-q t.first.src.u) : ℝ) := by
  simp only [seedDet,pose_sub,Axes.act_det]

theorem pose_sense (t : Plan I) (f g : Axes) (o o' : V) (q : I → P)
    (hn : seedDet t (pose f o q) ≠ 0) :
    sense t (pose f o q) = sense t (pose g o' q) ↔ f.positive = g.positive := by
  unfold sense Axes.positive
  rw [seed_pose,seed_pose]
  rw [seed_pose] at hn
  have hv := right_ne_zero_of_mul hn
  have hf := f.nonzero
  have hg := g.nonzero
  rw [decide_eq_decide,decide_eq_decide,mul_pos_iff,mul_pos_iff]
  grind

variable [DecidableEq I]

theorem Cover.congruent_iff (c : Cover G t) (m : Model G hands p)
    (m' : Model G hands' p') : Congruent p p' ↔ SameBoats t p p' := by
  refine ⟨fun h => h.boats t,fun h => ?_⟩
  obtain ⟨f,o,hp⟩ := c.replay m (bits := boat p) (fun _ _ => rfl)
  obtain ⟨g,o',hp'⟩ := c.replay m' h
  exact ⟨f.carry g, o' - f.carry g o, fun i => by
    rw [hp,hp']; exact move_pose f g o o' _ i⟩

theorem Cover.proper_iff (c : Cover G t) (m : Model G hands p)
    (m' : Model G hands' p') :
    Proper p p' ↔ SameBoats t p p' ∧ sense t p = sense t p' := by
  refine ⟨fun h => h.invariant t, ?_⟩
  rintro ⟨h,hs⟩
  obtain ⟨f,o,hp⟩ := c.replay m (bits := boat p) (fun _ _ => rfl)
  obtain ⟨g,o',hp'⟩ := c.replay m' h
  have hn := c.seed_ne m
  rw [hp] at hn
  rw [hp,hp'] at hs ⊢
  have he := (pose_sense t f g o o' _ hn).mp hs
  exact ⟨f.carry g, o' - f.carry g o, f.carry_proper g he, move_pose f g o o' _⟩

/-- With no hand requests there is always a model in the opposite proper
orbit, with the same labelled distance matrix and the same boat bits. -/
theorem Cover.opposite (c : Cover G t) (m : Model G [] p) :
    ∃ p', Model G [] p' ∧ SameBoats t p p' ∧ sense t p ≠ sense t p' := by
  obtain ⟨f,o,hp⟩ := c.replay m (bits := boat p) (fun _ _ => rfl)
  let q := place t (boat p)
  obtain ⟨g,hg⟩ := exists_axes (!f.positive)
  have hv := (valid_iff G f o [] q).mpr (by rw [← show p = pose f o q from hp]; exact m)
  have hv' : Valid G [] g.positive q :=
    ⟨hv.1,hv.2.1,hv.2.2.1,hv.2.2.2.1,by simp⟩
  refine ⟨pose g o q, (valid_iff G g o [] q).mp hv', ?_, ?_⟩
  · have h : Congruent p (pose g o q) :=
      ⟨f.carry g,o - f.carry g o,fun i => by rw [hp]; exact move_pose f g o o q i⟩
    exact h.boats t
  have hn := c.seed_ne m
  rw [hp] at hn
  intro he
  rw [hp] at he
  have := (pose_sense t f g o o q hn).mp he
  rw [hg] at this
  cases h : f.positive <;> simp [h] at this

/-- A single strict determinant inequality, at any position, chooses at
most one sense. Additional inequalities may rule out the orbit entirely. -/
theorem Cover.pinned_proper (c : Cover G t) (m : Model G hands p)
    (m' : Model G hands' p') (hb : SameBoats t p p')
    {h : Hand I} (hh : h ∈ hands) (hh' : h ∈ hands') : Proper p p' := by
  obtain ⟨f,o,hp⟩ := c.replay m (bits := boat p) (fun _ _ => rfl)
  obtain ⟨g,o',hp'⟩ := c.replay m' hb
  have u := m.oriented h hh
  have v := m'.oriented h hh'
  rw [hp,pose_sub,pose_sub,pose_sub,f.sign] at u
  rw [hp',pose_sub,pose_sub,pose_sub,g.sign] at v
  have hs : f.positive = g.positive := by
    cases hf : f.positive <;> cases hg : g.positive <;> simp [hf,hg] at u v ⊢ <;> linarith
  rw [hp,hp']
  exact ⟨f.carry g, o' - f.carry g o, f.carry_proper g hs, move_pose f g o o' _⟩

/-- Models of a fixed boat word on the cover, represented by a reference
placement p. Sites remain labelled. -/
abbrev Fiber (G : I → I → Prop) (t : Plan I) (hands : List (Hand I)) (p : I → V) :=
  {p' : I → V // Model G hands p' ∧ SameBoats t p p'}

theorem Fiber.proper_iff (c : Cover G t) (x y : Fiber G t hands p) :
    Proper x.val y.val ↔ sense t x.val = sense t y.val := by
  rw [c.proper_iff x.property.1 y.property.1]
  exact and_iff_right (fun r hr => (x.property.2 r hr).symm.trans (y.property.2 r hr))

def properMotion (c : Cover G t) (hands : List (Hand I)) (p : I → V) :
    Setoid (Fiber G t hands p) where
  r x y := Proper x.val y.val
  iseqv := {
    refl := fun x => (Fiber.proper_iff c x x).mpr rfl
    symm := fun {x y} h => (Fiber.proper_iff c y x).mpr ((Fiber.proper_iff c x y).mp h).symm
    trans := fun {x y z} h k => (Fiber.proper_iff c x z).mpr
      (((Fiber.proper_iff c x y).mp h).trans ((Fiber.proper_iff c y z).mp k))
  }

abbrev Senses (c : Cover G t) (hands : List (Hand I)) (p : I → V) :=
  Quotient (properMotion c hands p)

def readSense (c : Cover G t) (hands : List (Hand I)) (p : I → V) :
    Senses c hands p → Bool :=
  Quotient.lift (fun x : Fiber G t hands p => sense t x.val)
    (fun x y h => (Fiber.proper_iff c x y).mp h)

theorem Cover.two_senses (c : Cover G t) (m : Model G [] p) :
    Nat.card (Senses c [] p) = 2 := by
  have hinj : Function.Injective (readSense c [] p) := by
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y h
    exact Quotient.sound ((Fiber.proper_iff c x y).mpr h)
  obtain ⟨p',m',hb,hs⟩ := c.opposite m
  have hsurj : Function.Surjective (readSense c [] p) := by
    intro b
    by_cases h : sense t p = b
    · exact ⟨Quotient.mk _ ⟨p,m,fun _ _ => rfl⟩,h⟩
    refine ⟨Quotient.mk _ ⟨p',m',hb⟩, ?_⟩
    change sense t p' = b
    cases h₁ : sense t p <;> cases h₂ : sense t p' <;> cases b <;> simp_all
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨hinj,hsurj⟩), Nat.card_eq_fintype_card]
  decide

theorem Cover.one_sense (c : Cover G t) (m : Model G hands p) (hne : hands ≠ []) :
    Nat.card (Senses c hands p) = 1 := by
  obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil hands hne
  haveI : Nonempty (Senses c hands p) :=
    ⟨Quotient.mk _ ⟨p,m,fun _ _ => rfl⟩⟩
  haveI : Subsingleton (Senses c hands p) := by
    constructor
    intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro x y
    apply Quotient.sound
    exact c.pinned_proper x.property.1 y.property.1
      (fun r hr => (x.property.2 r hr).symm.trans (y.property.2 r hr)) hh hh
  exact Nat.card_unique

assert_kernel_only Cover.opposite
assert_kernel_only Cover.pinned_proper
assert_kernel_only Cover.two_senses
assert_kernel_only Cover.one_sense

assert_kernel_only Axes.carry_act
assert_kernel_only Axes.carry_proper
assert_kernel_only Cover.congruent_iff
assert_kernel_only Cover.proper_iff

end

end TetraStereo.Combinatorics.HexagonCage
