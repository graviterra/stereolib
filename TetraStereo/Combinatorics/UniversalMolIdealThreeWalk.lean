import TetraStereo.Combinatorics.UniversalMolIdealThree

/-!
# Equivalence of three turns and a transverse balance
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
open HexagonStrip
open scoped InnerProductSpace
variable {s d : ℝ} {i j k : ℕ} {a b c x y z : V}

theorem lead (hd : 0 < d) (ls : List Geometry) :
    Walk s d (List.replicate i .E ++ .Z :: ls) a b x ↔
      ∃ c y, Turn a c ∧ DiskTest d a i y ∧
        Walk s d ls c b (x - (advance s d i a + y + step s d a (a+c))) := by
  rw [append]
  constructor
  · rintro ⟨v,r,w,h,t,rfl⟩
    obtain ⟨rfl,_,e⟩ := (disk_polynomial s d hd ..).mp h
    obtain ⟨l,c,y,f,q,rfl⟩ := walk_cons.mp t
    obtain ⟨ha,hc,g,rfl⟩ := (frameZ ..).mp f
    exact ⟨c,_,⟨ha,hc,g⟩,e,by convert q using 1; abel⟩
  rintro ⟨c,y,h,e,q⟩
  refine ⟨a,advance s d i a + y,_,?_,Walk.cons ((frameZ ..).mpr
    ⟨h.1,h.2.1,h.2.2,rfl⟩) q,by abel⟩
  rw [disk_polynomial s d hd,add_sub_cancel_left]
  exact ⟨rfl,.inr h.1,e⟩

private theorem cancel (ab : Turn a b) (bc : Turn b c) (ca : Turn c a) :
    0 - (advance s d i a + x + step s d a (a+b)) -
      (advance s d j b + y + step s d b (b+c)) -
      (advance s d k c + z + step s d c (c+a)) = 0 ↔
      advance s d i a + advance s d j b + advance s d k c + x + y + z = 0 := by
  have t : step s d a (a+b) + step s d b (b+c) + step s d c (c+a) = 0 := by
    unfold step
    rw [show a = -(b+c) from eq_neg_of_add_eq_zero_left (triangle ab bc ca)]
    module
  rw [show 0 - (advance s d i a + x + step s d a (a+b)) -
      (advance s d j b + y + step s d b (b+c)) -
      (advance s d k c + z + step s d c (c+a)) =
      -(advance s d i a + advance s d j b + advance s d k c + x + y + z) -
      (step s d a (a+b) + step s d b (b+c) + step s d c (c+a)) by abel,t,sub_zero,neg_eq_zero]

theorem word_iff (hd : 0 < d) : Closes s d (word i j k) ↔ Balance s d i j k := by
  simp only [Closes,word,lead hd,walk_nil]
  constructor
  · rintro ⟨a,b,x,ab,hx,c,y,bc,hy,t,z,ct,hz,rfl,h⟩
    exact ⟨_,_,_,_,_,_,ab,bc,ct,hx,hy,hz,(cancel ab bc ct).mp h⟩
  rintro ⟨a,b,c,x,y,z,ab,bc,ca,hx,hy,hz,h⟩
  exact ⟨a,b,x,ab,hx,c,y,bc,hy,a,z,ca,hz,rfl,(cancel ab bc ca).mpr h⟩

assert_kernel_only lead
assert_kernel_only word_iff
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Three
