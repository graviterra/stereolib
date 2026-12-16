import TetraStereo.Combinatorics.UniversalMolIdealThreeHand
import TetraStereo.Combinatorics.UniversalMolIdealChain

/-!
# A signed volume on four consecutive carbons

The first two alkenes are an isolated E followed by a Z.
The observed determinant uses those two double bonds and the single
bond between them. Its image is computed exactly from marked solutions.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonStrip
open scoped InnerProductSpace
open private cancel from TetraStereo.Combinatorics.UniversalMolIdealThreeWalk
variable {s d : ℝ} {k : ℕ} {a b x t : V}

def rest (k : ℕ) : List Geometry :=
  List.replicate k .E ++ (.Z :: (List.replicate k .E ++ [.Z]))

def Front (s d : ℝ) (k : ℕ) (o p q r u v : V) : Prop :=
  Site s d .E o p q r ∧ Site s d .Z q r u v ∧ Chain s d (rest k) u v o p

noncomputable def vol (p q r u : V) := det (q-p) (r-q) (u-r)

theorem front_iff (s d : ℝ) (k : ℕ) :
    (∃ o p q r u v, Front s d k o p q r u v) ↔ ∃ o p, Chain s d (word 1 k k) o p o p := by
  change _ ↔ ∃ o p, Chain s d (.E :: .Z :: rest k) o p o p
  simp only [Chain,Front]
  constructor
  · rintro ⟨o,p,q,r,u,v,e,f,w⟩
    exact ⟨o,p,q,r,e,u,v,f,w⟩
  rintro ⟨o,p,q,r,e,u,v,f,w⟩
  exact ⟨o,p,q,r,u,v,e,f,w⟩

theorem marked_tail (hd : 0 < d) :
    Marked s d k a b x ↔ Turn a b ∧ DiskTest d a 1 x ∧
      Walk s d (rest k) b a (0 - (advance s d 1 a + x + MolIdeal.step s d a (a+b))) := by
  simp only [rest,lead hd,walk_nil]
  constructor
  · rintro ⟨c,y,z,ab,bc,ca,hx,hy,hz,h⟩
    exact ⟨ab,hx,c,y,bc,hy,a,z,ca,hz,rfl,(cancel ab bc ca).mpr h⟩
  rintro ⟨ab,hx,c,y,bc,hy,v,z,va,hz,rfl,h⟩
  exact ⟨c,y,z,ab,bc,va,hx,hy,hz,(cancel ab bc va).mp h⟩

private theorem one (hd : 0 < d) (ha : UnitDir a) :
    DiskTest d a 1 x ↔ ∃ t, Frame .E a t a ∧
      MolIdeal.step s d a t = advance s d 1 a + x := by
  have h := disk_polynomial s d hd 1 a a (advance s d 1 a + x)
  rw [add_sub_cancel_left,and_iff_right rfl,and_iff_right (Or.inr ha)] at h
  rw [← h]
  change Walk s d [.E] a a _ ↔ _
  rw [walk_cons]
  constructor
  · rintro ⟨t,v,y,f,w,h⟩
    obtain ⟨rfl,rfl⟩ := walk_nil.mp w
    exact ⟨t,f,by simpa using h.symm⟩
  rintro ⟨t,f,h⟩
  exact ⟨t,a,0,f,.nil _,by rw [h,add_zero]⟩

private theorem determinant (h : MolIdeal.step s d a t = advance s d 1 a + x) :
    det (d • t) (s • a) (d • (a+b)) = s*d*det a b x := by
  rw [show x = d • t - (d/2) • a from by
    rw [← add_sub_cancel_left (advance s d 1 a) x,← h]
    simp only [advance,MolIdeal.step,Nat.cast_one]
    module]
  simp [det]
  ring

def Observed (s d : ℝ) (k : ℕ) (l : ℝ) : Prop :=
  ∃ o p q r u v, Front s d k o p q r u v ∧ vol p q r u = l

theorem image (hd : 0 < d) (hs : 0 < s) (l : ℝ) :
    Observed s d k l ↔ ∃ a b x, Marked s d k a b x ∧ s*d*det a b x = l := by
  constructor
  · rintro ⟨o,p,q,r,u,v,⟨e,f,w⟩,rfl⟩
    rw [site_iff hs hd,frameE] at e
    rw [site_iff hs hd,frameZ] at f
    rw [chain_walk s d hs hd] at w
    obtain ⟨ha,ht,at',eq⟩ := e
    rw [eq] at f
    let a := edge s o p
    let b := edge s u v
    let t := edge d p q
    let x := MolIdeal.step s d a t - advance s d 1 a
    have h : MolIdeal.step s d a t = advance s d 1 a + x := by unfold x; abel
    have e : Frame .E a t a := (frameE ..).mpr ⟨ha,ht,at',rfl⟩
    have qr : s • a = r-q := by unfold a; rw [← eq,edge_scaled hs]
    have ru : d • (a+b) = u-r := by unfold a b; rw [← f.2.2.2,edge_scaled hd]
    refine ⟨a,b,x,(marked_tail hd).mpr ⟨⟨ha,f.2.1,f.2.2.1⟩,
      (one (s:=s) hd ha).mpr ⟨t,e,h⟩,?_⟩,?_⟩
    · have g : MolIdeal.step s d a (a+b) = r-q + (u-r) := by rw [MolIdeal.step,qr,ru]
      rw [← h,g,MolIdeal.step,show s • a = p-o from edge_scaled hs ..,
        show d • t = q-p from edge_scaled hd ..]
      convert w using 1
      abel
    rw [← determinant h,qr,ru,show d • t = q-p from edge_scaled hd ..]
    rfl

  rintro ⟨a,b,x,m,rfl⟩
  obtain ⟨ab,hx,w⟩ := (marked_tail hd).mp m
  obtain ⟨t,et,h⟩ := (one (s:=s) hd ab.1).mp hx
  let p := (0:V) + s • a
  let q := p + d • t
  let r := q + s • a
  let u := r + d • (a+b)
  let v := u + s • b
  refine ⟨0,p,q,r,u,v,⟨(site_iff hs hd ..).mpr ?_,(site_iff hs hd ..).mpr ?_,
    (chain_walk _ _ hs hd ..).mpr ?_⟩,?_⟩
  · simp only [p,q,r,edge_add hs,edge_add hd]
    exact et
  · simp only [q,r,u,v,edge_add hs,edge_add hd]
    exact (frameZ ..).mpr ⟨ab.1,ab.2.1,ab.2.2,rfl⟩
  · rw [show edge s u v = b from edge_add hs ..,show edge s 0 p = a from edge_add hs ..]
    rw [← h] at w
    convert w using 1
    unfold u r q p MolIdeal.step
    abel
  simp only [vol,u,r,q,add_sub_cancel_left]
  exact determinant h

assert_kernel_only front_iff
assert_kernel_only marked_tail
assert_kernel_only image
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
