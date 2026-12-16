import TetraStereo.Combinatorics.UniversalMolIdealFrame

/-!
# Exact displacement of an alternating chain of ideal planar double bonds

A step starts with a single bond of length s, then a double bond of
length d. Its output direction belongs to the next single bond. Local
planes can rotate around a shared single bond. No global plane is fixed.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

variable {s d : ℝ} {a b c r : V} {gs : List Geometry}

def step (s d : ℝ) (u t : V) := s • u + d • t

inductive Walk (s d : ℝ) : List Geometry → V → V → V → Prop where
  | nil (a : V) : Walk s d [] a a 0
  | cons {g : Geometry} {gs : List Geometry} {u t v w r : V}
    (frame : Frame g u t v) (tail : Walk s d gs v w r) :
    Walk s d (g :: gs) u w (step s d u t + r)

/-- A closed walk includes every ring edge, counting its displacement
once. Segment contacts and spatial injectivity can impose further tests. -/
def Closes (s d : ℝ) (gs : List Geometry) := ∃ a, Walk s d gs a a 0

theorem walk_nil : Walk s d [] a b r ↔ a = b ∧ r = 0 := by
  constructor
  · intro h; cases h; exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact .nil _

theorem walk_cons {g : Geometry} :
    Walk s d (g :: gs) a b r ↔ ∃ t v y, Frame g a t v ∧ Walk s d gs v b y ∧
      r = step s d a t + y := by
  constructor
  · intro h
    cases h with
    | cons h w => exact ⟨_,_,_,h,w,rfl⟩
  rintro ⟨t,v,y,h,w,rfl⟩
  exact .cons h w

theorem append (ls : List Geometry) :
    Walk s d (ls ++ gs) a b r ↔
      ∃ v x y, Walk s d ls a v x ∧ Walk s d gs v b y ∧ r = x+y := by
  induction ls generalizing a r with
  | nil => simp [walk_nil]
  | cons g ls ih =>
    rw [List.cons_append,walk_cons]
    constructor
    · rintro ⟨t,u,z,h,w,rfl⟩
      obtain ⟨v,x,y,p,q,rfl⟩ := ih.mp w
      exact ⟨v,_,y,.cons h p,q,(add_assoc ..).symm⟩
    · rintro ⟨v,x,y,p,q,rfl⟩
      obtain ⟨t,u,z,h,w,rfl⟩ := walk_cons.mp p
      exact ⟨t,u,_,h,ih.mpr ⟨v,z,y,w,q,rfl⟩,add_assoc ..⟩

theorem cut (s d : ℝ) (ls rs : List Geometry) :
    Closes s d (ls ++ rs) ↔ Closes s d (rs ++ ls) := by
  simp only [Closes,append]
  constructor <;> rintro ⟨u,v,x,y,p,q,h⟩ <;>
    exact ⟨v,u,y,x,q,p,h.trans (add_comm ..)⟩

def Turn (u v : V) : Prop :=
  UnitDir u ∧ UnitDir v ∧ ⟪u,v⟫_ℝ = -(1/2)

def Corners (b : V) : List V → Prop
  | [] => True
  | u :: us => Turn u (us.headD b) ∧ Corners b us

def Straight (p : V × V) :=
  UnitDir p.1 ∧ UnitDir p.2 ∧ ⟪p.1,p.2⟫_ℝ = 1/2

def extra (s d : ℝ) (e : List (V × V)) := (e.map fun p => step s d p.1 p.2).sum

/-- Eliminate every Z axis exactly. The boundary correction telescopes
even on an open chain. Only the E axes retain independent variables. -/
theorem Walk.reduce (h : Walk s d gs a b r) :
    ∃ (l : List V) (es : List (V × V)),
      l.length = gs.count .Z ∧ es.length = gs.count .E ∧ a = l.headD b ∧
      Corners b l ∧ (∀ p ∈ es, Straight p ∧ (p.1 ∈ l ∨ p.1 = b)) ∧
      r = (s+2*d) • l.sum + d • (b-a) + extra s d es := by
  induction h with
  | nil a => exact ⟨[],[],rfl,rfl,rfl,trivial,by simp,by simp [extra]⟩
  | @cons g rest u t v w x f _ ih =>
    obtain ⟨l,es,n,m,hv,co,ok,dx⟩ := ih
    cases g with
    | E =>
      obtain ⟨a,b,c,rfl⟩ := (frameE ..).mp f
      refine ⟨l,(v,t)::es,by simp [n],by simp [m],hv,co,?_,?_⟩
      · rw [List.forall_mem_cons]
        refine ⟨⟨⟨a,b,c⟩,?_⟩,ok⟩
        cases l with
        | nil => exact Or.inr hv
        | cons p ps => exact Or.inl (List.mem_cons.mpr (.inl hv))
      · rw [dx]
        simp only [extra,List.map_cons,List.sum_cons]
        abel
    | Z =>
      obtain ⟨a,b,c,rfl⟩ := (frameZ ..).mp f
      refine ⟨u::l,es,by simp [n],by simp [m],rfl,⟨?_,co⟩,?_,?_⟩
      · rw [← hv]
        exact ⟨a,b,c⟩
      · intro p hp
        exact ⟨(ok p hp).1,(ok p hp).2.imp_left (List.mem_cons_of_mem _)⟩
      · rw [dx,List.sum_cons,step]
        module

theorem counts (gs : List Geometry) :
    gs.count .Z + gs.count .E = gs.length := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    cases g <;> simp <;> omega

assert_kernel_only walk_nil
assert_kernel_only walk_cons
assert_kernel_only append
assert_kernel_only cut
assert_kernel_only Walk.reduce
assert_kernel_only counts

end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal
