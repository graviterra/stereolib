import TetraStereo.Combinatorics.HexagonCageLink

/-!
# From graph certificates to the two propagation formulas

Each screen reads the same graph, including links outside the spanning
tree. A boat bit is read from the squared distance between the poles.
-/

namespace TetraStereo.Combinatorics.HexagonCage
open HexagonStrip HexagonFrame

variable {I : Type} {G : I → I → Prop} {p : I → V} {hands : List (Hand I)}
  {r : Ring I} {w d y : I}

theorem Model.two (m : Model G hands p) (s : ∀ {i j}, G i j → G j i)
    (h : Legal G (.two r w d y)) :
    Two (p r.x) (p r.a) (p r.b) (p r.u) (p r.c) (p r.z) (p w) (p d) (p y) := by
  obtain ⟨h,k,huw,hzy⟩ := h
  simp only [Link.src, Link.dst] at h k
  have n := h.nodup
  have t := k.nodup
  simp [Ring.sites] at n t
  refine ⟨m.bond _ _ (s h.xa),m.bond _ _ h.bx,m.bond _ _ (s h.au),m.bond _ _ h.zb,
    m.bond _ _ (s h.uc),m.bond _ _ h.cz,m.bond _ _ (s k.au),m.bond _ _ k.zb,
    m.bond _ _ (s k.uc),m.bond _ _ k.cz,
    m.span _ _ _ h.xa (s h.bx) ?_,m.span _ _ _ h.au (s h.xa) ?_,
    m.span _ _ _ (s h.zb) h.bx ?_,m.span _ _ _ k.au (s k.xa) ?_,
    m.span _ _ _ (s k.zb) k.bx ?_,m.span _ _ _ h.au k.au huw,
    m.span _ _ _ (s h.zb) (s k.zb) hzy,m.span _ _ _ (s h.uc) h.cz ?_,
    m.span _ _ _ (s k.uc) k.cz ?_,m.span _ _ _ h.uc (s h.au) ?_,
    m.span _ _ _ (s h.cz) h.zb ?_,m.span _ _ _ k.uc (s k.au) ?_,
    m.span _ _ _ (s k.cz) k.zb ?_⟩ <;> grind

theorem Model.three (m : Model G hands p) (s : ∀ {i j}, G i j → G j i)
    (h : Cycle G r) (hx : G r.x w) (hy : G w y) (hc : G r.c y)
    (ha : r.a ≠ w) (hb : r.b ≠ w) (_hu : r.u ≠ y) (_hz : r.z ≠ y) (hyx : y ≠ r.x) (hcw : r.c ≠ w) :
    Three (p r.x) (p r.a) (p r.u) (p r.c) (p r.z) (p r.b) (p w) (p y) := by
  have n := h.nodup
  simp [Ring.sites] at n
  refine ⟨m.bond _ _ (s h.xa),m.bond _ _ h.bx,m.bond _ _ (s hx),
    m.bond _ _ (s h.au),m.bond _ _ h.zb,m.bond _ _ (s hy),m.bond _ _ (s h.uc),
    m.bond _ _ h.cz,m.bond _ _ hc,
    m.span _ _ _ h.xa (s h.bx) ?_,m.span _ _ _ h.xa hx ha,
    m.span _ _ _ (s h.bx) hx hb,m.span _ _ _ h.au (s h.xa) ?_,
    m.span _ _ _ (s h.zb) h.bx ?_,m.span _ _ _ hy (s hx) ?_,
    m.span _ _ _ h.uc (s h.au) ?_,m.span _ _ _ (s h.cz) h.zb ?_,
    m.span _ _ _ (s hc) (s hy) ?_⟩ <;> grind
noncomputable def boat (p : I → V) (r : Ring I) : Bool :=
  decide (‖p r.c - p r.x‖^2 = 25/9)

structure Form (p : I → V) (r : Ring I) (a b c : V) (i : Bool) : Prop where
  tetra : Tetra a b c
  A : p r.a = p r.x + a
  B : p r.b = p r.x + b
  U : p r.u = p r.x + (a-c)
  Z : p r.z = p r.x + (b-c)
  C : p r.c = p r.x + distal a b c i

theorem Form.read {a b c : V} {i : Bool} (h : Form p r a b c i) : boat p r = i := by
  unfold boat
  rw [h.C,add_sub_cancel_left,(h.tetra.opposites i).1]
  cases i <;> norm_num

theorem Form.recover {a b c : V} {i : Bool} (h : Form p r a b c i) :
    Form p r a b c (boat p r) := h.read.symm ▸ h

theorem Model.third (m : Model G hands p) (s : ∀ {i j}, G i j → G j i)
    (h : Cycle G r) (ht : Third G r) : boat p r = true := by
  obtain ⟨w,y,hx,hy,hc,ha,hb,hu,hz,hyx,hcw⟩ := ht
  obtain ⟨a,b,c,t,A,B,U,Z,C,_⟩ := (m.three s h hx hy hc ha hb hu hz hyx hcw).normal
  exact (show Form p r a b c true from ⟨t,A,B,U,Z,C⟩).read

def Link.long : Link I → Bool
  | .two .. => false
  | .three .. => true

theorem Model.local_form (m : Model G hands p) (s : ∀ {i j}, G i j → G j i)
    {l : Link I} (h : Legal G l) :
    ∃ a b c, Form p l.src a b c (boat p l.src) ∧
      Form p l.dst a (if l.long then fourth a b c else b)
        (if l.long then c else fourth a b c) (boat p l.dst) := by
  cases l with
  | two r w d y =>
    obtain ⟨a,b,c,i,j,t,A,B,U,Z,C,W,Y,D⟩ := (m.two s h).normal
    refine ⟨a,b,c,Form.recover (i := i) ⟨t,A,B,U,Z,C⟩,?_⟩
    exact Form.recover (i := j) ⟨t.fourth,A,B,W,Y,D⟩
  | three r w y =>
    obtain ⟨h,k,hb,hz⟩ := h
    simp only [Link.src,Link.dst] at h k
    have n := k.nodup
    simp [Ring.sites] at n
    obtain ⟨a,b,c,t,A,B,U,Z,C,W,Y⟩ :=
      (m.three s h (s k.bx) (s k.zb) k.cz (by grind) hb (by grind) hz (by grind) (by grind)).normal
    have t' : Tetra a (fourth a b c) c :=
      ⟨t.aa,t.fourth.cc,t.cc,t.fourth.ac,t.ac,(real_inner_comm _ _).trans t.c_fourth⟩
    refine ⟨a,b,c,Form.recover (i := true) ⟨t,A,B,U,Z,C⟩,?_⟩
    exact Form.recover (i := true) ⟨t',A,W,U,Y,C⟩

assert_kernel_only Model.third
assert_kernel_only Model.local_form

end TetraStereo.Combinatorics.HexagonCage
