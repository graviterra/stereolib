import TetraStereo.Combinatorics.HexagonCageLocal

/-!
# Propagating one ring at a time

Writing a site twice is safe on the branch belonging to a model.
Other branches must still pass the independent full graph screen.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonFrame
open scoped InnerProductSpace

variable {I : Type}

theorem initial {a b c : V} (t : Tetra a b c) :
    ∃ f : Axes, f.act qa = a ∧ f.act qb = b ∧ f.act qc = c := by
  let x := (1/2:ℝ) • (a+b)
  let y := (1/2:ℝ) • (a+c)
  let z := (-1/2:ℝ) • (b+c)
  have h : ⟪x,x⟫_ℝ = 1/3 ∧ ⟪y,y⟫_ℝ = 1/3 ∧ ⟪z,z⟫_ℝ = 1/3 ∧
      ⟪x,y⟫_ℝ = 0 ∧ ⟪x,z⟫_ℝ = 0 ∧ ⟪y,z⟫_ℝ = 0 := by
    simp only [x,y,z,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right]
    simp only [real_inner_self_eq_norm_sq,t.aa,t.bb,t.cc,t.ab,t.ba,t.ac,t.ca,t.bc,t.cb]
    norm_num
  obtain ⟨xx,yy,zz,xy,xz,yz⟩ := h
  refine ⟨⟨x,y,z,xx,yy,zz,xy,xz,yz⟩,?_,?_,?_⟩ <;>
    simp [Axes.act,qa,qb,qc,x,y,z] <;> module

def offset (a b c : P) (i : Bool) : P := if i then (-5/3:ℚ) • c else a+b-c

theorem act_offset (f : Axes) (a b c : P) (i : Bool) :
    f.act (offset a b c i) = distal (f.act a) (f.act b) (f.act c) i := by
  cases i <;> simp [offset,distal,f.act_smul,f.act_add,f.act_sub]

def Aligned (p : I → V) (f : Axes) (o : V) (q : I → P) (S : List I) :=
  ∀ i ∈ S, pose f o q i = p i

variable [DecidableEq I]

def write (q : I → P) (r : Ring I) (X a b c : P) (boatBit : Bool) (i : I) : P :=
  if i = r.x then X else
  if i = r.a then X+a else
  if i = r.b then X+b else
  if i = r.u then X+(a-c) else
  if i = r.z then X+(b-c) else
  if i = r.c then X+offset a b c boatBit else q i

def advance (bits : Ring I → Bool) (q : I → P) (l : Link I) : I → P :=
  let r := l.src
  let X := q r.x
  let a := q r.a - X
  let b := q r.b - X
  let c := q r.a - q r.u
  let d := -(a+b+c)
  write q l.dst X a (if l.long then d else b) (if l.long then c else d) (bits l.dst)

variable {p : I → V} {f : Axes} {o : V} {q : I → P} {S : List I}
  {r : Ring I} {X a b c : P} {i : Bool}

theorem Aligned.write (h : Aligned p f o q S) (hx : o + f.act X = p r.x)
    (t : Form p r (f.act a) (f.act b) (f.act c) i) :
    Aligned p f o (HexagonCage.write q r X a b c i) (r.sites ++ S) := by
  intro j hj
  simp [Ring.sites] at hj
  unfold pose HexagonCage.write
  split
  · subst j; exact hx
  split
  · subst j; rw [f.act_add,← add_assoc,hx,t.A]
  split
  · subst j; rw [f.act_add,← add_assoc,hx,t.B]
  split
  · subst j; rw [f.act_add,← add_assoc,hx,f.act_sub,t.U]
  split
  · subst j; rw [f.act_add,← add_assoc,hx,f.act_sub,t.Z]
  split
  · subst j; rw [f.act_add,← add_assoc,hx,act_offset,t.C]
  exact h j (by grind)

theorem Aligned.advance {G : I → I → Prop} {hands : List (Hand I)} {l : Link I}
    (h : Aligned p f o q S) (s : ∀ {i j}, G i j → G j i) (m : Model G hands p)
    (hl : Legal G l) (sub : l.src.sites ⊆ S)
    {bits : Ring I → Bool} (hb : bits l.dst = boat p l.dst) :
    Aligned p f o (HexagonCage.advance bits q l) (l.dst.sites ++ S) := by
  obtain ⟨u,v,w,t,k⟩ := m.local_form s hl
  have ha : ∀ i ∈ l.src.sites, pose f o q i = p i := fun i hi => h i (sub hi)
  have hx := ha l.src.x (by simp [Ring.sites])
  have e₁ := ha l.src.a (by simp [Ring.sites])
  have e₂ := ha l.src.b (by simp [Ring.sites])
  have e₃ := ha l.src.u (by simp [Ring.sites])
  have ea : f.act (q l.src.a-q l.src.x) = u := by rw [← pose_sub f o,e₁,hx,t.A,add_sub_cancel_left]
  have eb : f.act (q l.src.b-q l.src.x) = v := by rw [← pose_sub f o,e₂,hx,t.B,add_sub_cancel_left]
  have ec : f.act (q l.src.a-q l.src.u) = w := by
    rw [← pose_sub f o,e₁,e₃,t.A,t.U]; abel
  have same : l.dst.x = l.src.x := by cases l <;> rfl
  unfold HexagonCage.advance
  apply h.write (by rw [same]; exact hx)
  rw [hb]
  cases e : l.long <;> simp only [e, Bool.false_eq_true, if_true,if_false,
    f.act_neg, f.act_add,ea,eb,ec] at k ⊢ <;> exact k

assert_kernel_only initial
assert_kernel_only Aligned.write
assert_kernel_only Aligned.advance

end TetraStereo.Combinatorics.HexagonCage
