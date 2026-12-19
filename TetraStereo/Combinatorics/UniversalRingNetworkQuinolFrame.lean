import TetraStereo.Combinatorics.UniversalRingNetworkQuinolGeometry
import TetraStereo.Combinatorics.UniversalRingNetworkQuinolAuto

/-!
# From local hydroquinone measurements to the two-circle model

Lengths are in hundredths of an angstrom. Squared distances between the
ends of a two-bond path encode its angle once the two lengths are known.
-/

namespace TetraStereo.Combinatorics.RingBoundary.Network.Quinol
open HexagonStrip Flex Role UniversalStereo.Path
noncomputable section

variable {q : Site → V} {y z : Arm}

def Hydroxyl (q : Site → V) : Prop := ∀ s,
    table q ((s,tail),(s,oxy)) = 9216 ∧ table q ((s,tail),(s,ipso)) = 37433

def Registered (q : Site → V) : Prop :=
  (∀ i : Site, i.2 ≠ tail → q i = refPose i) ∧ Hydroxyl q

private theorem tail_position (r : Registered q) (s : Bool) :
    q (s,tail) 0 = (axis (s,tail) : ℝ) ∧ (q (s,tail) 1)^2 + (q (s,tail) 2)^2 = 8192 := by
  obtain ⟨a,b⟩ := r.2 s
  change ‖q (s,tail) - q (s,oxy)‖^2 = 9216 at a
  change ‖q (s,tail) - q (s,ipso)‖^2 = 37433 at b
  rw [r.1 (s,oxy) (show oxy ≠ tail by decide),sq3] at a
  rw [r.1 (s,ipso) (show ipso ≠ tail by decide),sq3] at b
  cases s <;> norm_num [refPose,pose,offset,axis,signZ,along,across,
    Matrix.cons_val_two,show oxy ≠ tail by decide,show ipso ≠ tail by decide] at a b ⊢
  · have hx : q (false,tail) 0 = -311 := by linarith only [a,b]
    rw [hx] at a
    exact ⟨hx,by linarith only [a]⟩
  have hx : q (true,tail) 0 = 311 := by linarith only [a,b]
  rw [hx] at a
  exact ⟨hx,by linarith only [a]⟩

theorem registered_iff : Registered q ↔ ∃ y z, Circle y z ∧ q = pose y z := by
  constructor
  · intro r
    refine ⟨fun s => q (s,tail) 1,fun s => q (s,tail) 2,fun s => (tail_position r s).2,?_⟩
    funext i
    by_cases e : i.2 = tail
    · obtain ⟨s,a⟩ := i
      change a = tail at e
      subst a
      ext j
      fin_cases j <;> simp [pose,across,offset,Matrix.cons_val_two,(tail_position r s).1]
    exact (r.1 i e).trans (fixed_scaffold e).symm
  rintro ⟨y,z,h,rfl⟩
  exact ⟨fun _ n => fixed_scaffold n,lengths h⟩

theorem planar_iff : (∀ i, pose y z i 2 = 0) ↔ z = 0 := by
  refine ⟨fun h => funext fun s => ?_,?_⟩
  · simpa [pose,offset,Matrix.cons_val_two] using h (s,tail)
  rintro rfl i
  simp [pose,offset,Matrix.cons_val_two]

private def heightUnit (i : Site) : ℤ := if i.2 = tail then 64 else 0

private def refSq (i j : Site) : ℤ :=
  (axis i - axis j)^2 + 3*(across i.2 - across j.2)^2 +
  2*(heightUnit i - heightUnit j)^2

private theorem measure (i j : Site) : table refPose (i,j) = (refSq i j : ℝ) := by
  have u (k : Site) : offset (fun _ => 0) k = 0 := by simp [offset]
  have v (k : Site) : offset (fun _ => 64 * √2) k = (heightUnit k : ℝ) * √2 := by
    by_cases e : k.2 = tail <;> simp [offset,heightUnit,e]
  rw [refPose,coord,u,u,v,v,add_zero,add_zero,← sub_mul,← sub_mul,mul_pow,mul_pow]
  norm_num [refSq]
  ring

def bondSq (i j : Site) : ℤ :=
  if aromatic i j then 19600
  else if i.2 = tail ∨ j.2 = tail then 9216
  else if i.2 = oxy ∨ j.2 = oxy then 19321
  else 11664

theorem bond_lengths (h : Circle y z) (i j : Site) (e : Bond i j) :
    table (pose y z) (i,j) = (bondSq i j : ℝ) := by
  have check : ∀ i j, Bond i j → refSq i j = bondSq i j := by decide
  rw [locked h i j e,measure,check i j e]

def LocalGeometry (q : Site → V) : Prop :=
  Locked Bond refPose q ∧
  ∀ i j k, Bond i j → Bond j k → table q (i,k) = table refPose (i,k)

theorem local_geometry (h : Circle y z) : LocalGeometry (pose y z) := by
  refine ⟨locked h,?_⟩
  have ends : ∀ i j k, Bond i j → Bond j k →
      i = k ∨ (i.2 ≠ tail ∧ k.2 ≠ tail) ∨
      (i.2 = tail ∧ k = (i.1,ipso)) ∨ (k.2 = tail ∧ i = (k.1,ipso)) := by decide
  have ht (i : Site) (hi : i.2 = tail) :
      table (pose y z) (i,(i.1,ipso)) = table refPose (i,(i.1,ipso)) := by
    obtain ⟨s,t⟩ := i
    change t = tail at hi
    subst t
    exact (lengths h s).2.trans (lengths ref_circle s).2.symm
  intro i j k a b
  rcases ends i j k a b with rfl|⟨s,t⟩|⟨s,rfl⟩|⟨t,rfl⟩
  · simp [table]
  · simp only [table,fixed_scaffold s,fixed_scaffold t]
  · exact ht i s
  simpa only [table,norm_sub_rev (pose y z k) (pose y z (k.1,ipso)),
    norm_sub_rev (refPose k) (refPose (k.1,ipso))] using ht k t

/-- For four consecutive vertices, subtract twice the middle bond
vector from the long chord. Its squared norm is the excess over the
squared regular-hexagon diameter. -/
theorem diameter_lower (a b c d : V) (l : ℝ)
    (ab : ‖a-b‖^2 = l) (bc : ‖b-c‖^2 = l) (cd : ‖c-d‖^2 = l)
    (ac : ‖a-c‖^2 = 3*l) (bd : ‖b-d‖^2 = 3*l) : 4*l ≤ ‖a-d‖^2 := by
  simp only [sq3] at *
  have aux (i : Fin 3) := sq_nonneg (d i - a i - 2*(c i - b i))
  linarith only [ab,bc,cd,ac,bd,aux 0,aux 1,aux 2]

/-- Add the two directed opposite bond vectors. The squared norm is the
joint slack of their two squared diameters. -/
theorem diameter_upper (a b d e : V) (l : ℝ)
    (ab : ‖a-b‖^2 = l) (de : ‖d-e‖^2 = l)
    (ae : ‖a-e‖^2 = 3*l) (bd : ‖b-d‖^2 = 3*l) :
    ‖a-d‖^2 + ‖b-e‖^2 ≤ 8*l := by
  simp only [sq3] at *
  have aux (i : Fin 3) := sq_nonneg (b i - a i + (e i - d i))
  linarith only [ab,de,ae,bd,aux 0,aux 1,aux 2]

private def nextC : Site → Site
  | (x,ipso) => (x,flank x)
  | (x,flank y) => if x = y then (!x,flank y) else (x,ipso)
  | i => i

private def Near (i j : Site) : Prop := Bond i j ∨ ∃ k, Bond i k ∧ Bond k j
private instance : DecidableRel Near := fun i j => by unfold Near; infer_instance

private theorem local_pair (h : LocalGeometry q) {i j : Site} (n : Near i j) :
    table q (i,j) = table refPose (i,j) := by
  rcases n with e|⟨k,a,b⟩
  · exact h.1 _ _ e
  exact h.2 _ _ _ a b

private def Opp (i j : Site) := atomicNumber i = 6 ∧ atomicNumber j = 6 ∧ refSq i j = 78400
private instance : DecidableRel Opp := fun i j => by unfold Opp; infer_instance

private theorem cc (h : LocalGeometry q) {i j : Site} {d : ℤ}
    (v : Near i j ∧ refSq i j = d) : ‖q i - q j‖^2 = (d : ℝ) := by
  change table q (i,j) = _
  rw [local_pair h v.1,measure,v.2]

private theorem lower_bound (h : LocalGeometry q) (i j : Site) (e : Opp i j) :
    78400 ≤ ‖q i - q j‖^2 := by
  have path : ∀ i j, Opp i j →
      (Near i (nextC i) ∧ refSq i (nextC i) = 19600) ∧
      (Near (nextC i) (nextC (nextC i)) ∧ refSq (nextC i) (nextC (nextC i)) = 19600) ∧
      (Near (nextC (nextC i)) j ∧ refSq (nextC (nextC i)) j = 19600) ∧
      (Near i (nextC (nextC i)) ∧ refSq i (nextC (nextC i)) = 58800) ∧
      (Near (nextC i) j ∧ refSq (nextC i) j = 58800) := by decide
  obtain ⟨a,b,c,d,f⟩ := path i j e
  have u := diameter_lower (q i) (q (nextC i)) (q (nextC (nextC i))) (q j) 19600
    (by exact_mod_cast cc h a)
    (by exact_mod_cast cc h b) (by exact_mod_cast cc h c)
    (by norm_num; exact_mod_cast cc h d) (by norm_num; exact_mod_cast cc h f)
  norm_num at u
  exact u

/-- All fifteen carbon distances follow from the ring's local data. -/
theorem carbon_frame (h : LocalGeometry q) (i j : Site)
    (a : atomicNumber i = 6) (b : atomicNumber j = 6) :
    table q (i,j) = table refPose (i,j) := by
  have split : ∀ i j, atomicNumber i = 6 → atomicNumber j = 6 →
      i = j ∨ Near i j ∨ Opp i j := by decide
  rcases split i j a b with rfl|n|e
  · simp [table]
  · exact local_pair h n
  have along_edges : ∀ i j, Opp i j → Opp (nextC i) (nextC j) ∧
      (Near i (nextC i) ∧ refSq i (nextC i) = 19600) ∧
      (Near j (nextC j) ∧ refSq j (nextC j) = 19600) ∧
      (Near i (nextC j) ∧ refSq i (nextC j) = 58800) ∧
      (Near (nextC i) j ∧ refSq (nextC i) j = 58800) := by decide
  obtain ⟨e',u,v,w,t⟩ := along_edges i j e
  have up := diameter_upper (q i) (q (nextC i)) (q j) (q (nextC j)) 19600
    (by exact_mod_cast cc h u) (by exact_mod_cast cc h v)
    (by norm_num; exact_mod_cast cc h w) (by norm_num; exact_mod_cast cc h t)
  rw [measure,e.2.2]
  norm_num [table]
  linarith only [up,lower_bound h i j e,lower_bound h _ _ e']

/-- Three squared distances force a target in the affine span of their
centres. Here the three affine weights are proportional to
`140 + 2r, -r, -r` where r is the radial bond length. -/
private theorem force_radial (x t a b c : V) (r : ℝ)
    (aff : ∀ k, 140 * t k = (140 + 2*r) * a k - r * b k - r * c k)
    (ha : ‖x-a‖^2 = ‖t-a‖^2) (hb : ‖x-b‖^2 = ‖t-b‖^2)
    (hc : ‖x-c‖^2 = ‖t-c‖^2) : x = t := by
  have zero : 140 * ‖x - t‖^2 = 0 := by
    simp only [sq3] at ha hb hc ⊢
    linear_combination (140 + 2*r)*ha - r*hb - r*hc -
      2*(x 0 - t 0)*aff 0 - 2*(x 1 - t 1)*aff 1 - 2*(x 2 - t 2)*aff 2
  simpa [sub_eq_zero] using zero

private def anchors : Site → Site × Site × Site × ℤ
  | (x,oxy) => ((x,ipso),(x,flank false),(x,flank true),139)
  | (x,ringH y) => ((x,flank y),(x,ipso),(!x,flank y),108)
  | i => (i,i,i,0)

private theorem affine_data (i : Site) (n : i.2 ≠ tail) (e : atomicNumber i ≠ 6) :
    ∃ a b c : Site, ∃ r : ℝ,
      (Near i a ∧ atomicNumber a = 6) ∧ (Near i b ∧ atomicNumber b = 6) ∧
      (Near i c ∧ atomicNumber c = 6) ∧
      ∀ k, 140 * refPose i k = (140 + 2*r) * refPose a k - r * refPose b k - r * refPose c k := by
  have info : ∀ i : Site, i.2 ≠ tail → atomicNumber i ≠ 6 →
      let (a,b,c,r) := anchors i
      (Near i a ∧ atomicNumber a = 6) ∧ (Near i b ∧ atomicNumber b = 6) ∧
      (Near i c ∧ atomicNumber c = 6) ∧ a.2 ≠ tail ∧ b.2 ≠ tail ∧ c.2 ≠ tail ∧
      140 * axis i = (140 + 2*r) * axis a - r * axis b - r * axis c ∧
      140 * across i.2 = (140 + 2*r) * across a.2 - r * across b.2 - r * across c.2 := by decide
  have z := info i n e
  obtain ⟨a,b,c,r,ar⟩ : ∃ a b c r, anchors i = (a,b,c,r) :=
    ⟨(anchors i).1,(anchors i).2.1,(anchors i).2.2.1,(anchors i).2.2.2,rfl⟩
  rw [ar] at z
  obtain ⟨p,s,t,na,nb,nc,hx,hy⟩ := z
  refine ⟨a,b,c,r,p,s,t,fun k => ?_⟩
  fin_cases k <;> simp [refPose,pose,offset,n,na,nb,nc,Matrix.cons_val_two]
  · exact_mod_cast hx
  have h : 140 * (across i.2 : ℝ) = (140 + 2*(r:ℝ)) * across a.2 -
      (r:ℝ) * across b.2 - (r:ℝ) * across c.2 := by exact_mod_cast hy
  linear_combination √3 * h

theorem frame_motion (h : LocalGeometry q) :
    ∃ F : Motion, Registered (F ∘ q) := by
  let C := {i : Site // atomicNumber i = 6}
  let pick : C → Site := Subtype.val
  obtain ⟨F,f⟩ := (motion_iff (p := q ∘ pick) (q := refPose ∘ pick)).mp
    (fun i j => carbon_frame h _ _ i.property j.property)
  have carb (i : Site) (hi : atomicNumber i = 6) : F (q i) = refPose i := f ⟨i,hi⟩
  have move (i j : Site) (e : Near i j) :
      table (F ∘ q) (i,j) = table refPose (i,j) := by
    rw [← local_pair h e]
    simp only [table,Function.comp_apply,← dist_eq_norm,F.dist_eq]
  refine ⟨F,?_,?_⟩
  · intro i n
    by_cases e : atomicNumber i = 6
    · exact carb i e
    obtain ⟨a,b,c,r,pa,pb,pc,aff⟩ := affine_data i n e
    have same (j : Site) (u : Near i j ∧ atomicNumber j = 6) :
        ‖F (q i) - refPose j‖^2 = ‖refPose i - refPose j‖^2 := by
      simpa only [table,Function.comp_apply,carb j u.2] using move i j u.1
    exact force_radial _ _ _ _ _ r aff (same a pa) (same b pb) (same c pc)
  intro s
  have tail_near : ∀ s, Near (s,tail) (s,oxy) ∧ Near (s,tail) (s,ipso) := by decide
  rw [move _ _ (tail_near s).1,move _ _ (tail_near s).2]
  exact lengths ref_circle s

/-- No rigidity hypothesis, planarity condition, independent scaffold
distances or injectivity requirement. Bond and angle data alone force
every placement to be a two-circle pose up to one ambient isometry. -/
theorem local_geometry_iff :
    LocalGeometry q ↔ ∃ y z, Circle y z ∧ table q = table (pose y z) := by
  constructor
  · intro h
    obtain ⟨F,r⟩ := frame_motion h
    obtain ⟨y,z,c,e⟩ := registered_iff.mp r
    refine ⟨y,z,c,?_⟩
    rw [← e]
    funext ij
    simp only [table,Function.comp_apply,← dist_eq_norm,F.dist_eq]
  rintro ⟨y,z,c,e⟩
  have hg := local_geometry c
  exact ⟨fun i j h => (congrFun e (i,j)).trans (hg.1 i j h),
    fun i j k a b => (congrFun e (i,k)).trans (hg.2 i j k a b)⟩

theorem bond_inventory :
    (Finset.univ.filter (fun p : Site × Site => Bond p.1 p.2)).card = 2 * 14 := by decide

def bondLength (i j : Site) : ℤ :=
  if aromatic i j then 140
  else if i.2 = tail ∨ j.2 = tail then 96
  else if i.2 = oxy ∨ j.2 = oxy then 139
  else 108

theorem measured_bond (h : LocalGeometry q) (i j : Site) (e : Bond i j) :
    table q (i,j) = (bondLength i j : ℝ)^2 := by
  have check : ∀ i j, bondSq i j = (bondLength i j)^2 := by decide
  rw [h.1 _ _ e,refPose,bond_lengths ref_circle _ _ e,check]
  norm_cast

set_option maxHeartbeats 1000000 in
/-- Twice the cosine times the incident lengths. Every genuine wedge
has cosine −1/2 at C and −1/3 at O. -/
theorem measured_wedge (h : LocalGeometry q) (i j k : Site)
    (a : Bond i j) (b : Bond j k) (ne : i ≠ k) :
    table q (i,j) + table q (j,k) - table q (i,k) =
      (if atomicNumber j = 8 then (-2:ℝ)/3 else -1) *
      (bondLength i j : ℝ) * (bondLength j k : ℝ) := by
  have check : ∀ i j k, Bond i j → Bond j k → i ≠ k →
      3 * (refSq i j + refSq j k - refSq i k) =
        (if atomicNumber j = 8 then -2 else -3) * bondLength i j * bondLength j k := by decide
  have w := check i j k a b ne
  rw [h.1 _ _ a,h.1 _ _ b,h.2 _ _ _ a b,measure,measure,measure]
  by_cases o : atomicNumber j = 8 <;> simp only [o,if_true,if_false] at w ⊢ <;>
    have wr := congrArg (fun x : ℤ => (x : ℝ)) w <;> push_cast at wr <;> linarith only [wr]

/-- A reference-free prescription. Only bonds and ordered incident bond
pairs with distinct endpoints occur. -/
def InternalCoordinates (q : Site → V) : Prop :=
  (∀ i j, Bond i j → table q (i,j) = (bondLength i j : ℝ)^2) ∧
  ∀ i j k, Bond i j → Bond j k → i ≠ k →
    table q (i,j) + table q (j,k) - table q (i,k) =
      (if atomicNumber j = 8 then (-2:ℝ)/3 else -1) *
      (bondLength i j : ℝ) * (bondLength j k : ℝ)

theorem internal_iff : InternalCoordinates q ↔ LocalGeometry q := by
  refine ⟨fun h => ?_,fun h => ⟨measured_bond h,measured_wedge h⟩⟩
  have r : LocalGeometry refPose := local_geometry ref_circle
  have e : Locked Bond refPose q :=
    fun i j b => (h.1 i j b).trans (measured_bond r i j b).symm
  refine ⟨e,fun i j k a b => ?_⟩
  by_cases ne : i = k
  · simp [ne,table]
  have d := (h.2 i j k a b ne).trans (measured_wedge r i j k a b ne).symm
  rw [e i j a,e j k b] at d
  linarith only [d]

theorem chemistry_iff :
    InternalCoordinates q ↔ ∃ y z, Circle y z ∧ table q = table (pose y z) :=
  internal_iff.trans local_geometry_iff

assert_kernel_only registered_iff
assert_kernel_only planar_iff
assert_kernel_only bond_lengths
assert_kernel_only local_geometry
assert_kernel_only diameter_lower
assert_kernel_only diameter_upper
assert_kernel_only carbon_frame
assert_kernel_only frame_motion
assert_kernel_only local_geometry_iff
assert_kernel_only bond_inventory
assert_kernel_only measured_bond
assert_kernel_only measured_wedge
assert_kernel_only internal_iff
assert_kernel_only chemistry_iff

end
end TetraStereo.Combinatorics.RingBoundary.Network.Quinol
