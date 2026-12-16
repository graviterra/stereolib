import TetraStereo.Combinatorics.UniversalMolIdealWalk

/-!
# Coordinate realization of an alternating walk

The two endpoints of each single bond are shared between successive
alkene sites. Closing identifies both endpoints of the last single
with the first. The coordinate predicate allows coincident nonadjacent
atoms and does not test unrelated segments for intersection.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal
open HexagonStrip
open scoped InnerProductSpace
noncomputable section

/-- The two angles are measured with forward vectors along the chain.
Their cosine 1/2 means a bond angle of 120° at each alkene carbon. -/
def Site (s d : ℝ) (g : Geometry) (x y z w : V) : Prop :=
  ‖y-x‖ = s ∧ ‖z-y‖ = d ∧ ‖w-z‖ = s ∧
    ⟪y-x,z-y⟫_ℝ = s*d/2 ∧ ⟪z-y,w-z⟫_ℝ = s*d/2 ∧
    Alkene g (z-y) (x-y) (w-z)

def Chain (s d : ℝ) : List Geometry → V → V → V → V → Prop
  | [], x, y, z, w => x = z ∧ y = w
  | g :: gs, x, y, z, w => ∃ a b, Site s d g x y a b ∧ Chain s d gs a b z w

def edge (s : ℝ) (x y : V) := s⁻¹ • (y-x)

variable {s d : ℝ} {x y z w u t v : V} {g : Geometry} {gs : List Geometry}

theorem edge_scaled (hs : 0 < s) (x y : V) : s • edge s x y = y-x :=
  smul_inv_smul₀ hs.ne' _

theorem edge_add (hs : 0 < s) (x u : V) : edge s x (x + s • u) = u := by
  rw [edge,add_sub_cancel_left,inv_smul_smul₀ hs.ne']

private theorem scaled_length (hs : 0 < s) (u : V) : ‖s • u‖ = s ↔ UnitDir u := by
  rw [UnitDir,real_inner_self_eq_norm_sq,norm_smul,Real.norm_eq_abs,abs_of_pos hs,
    mul_eq_left₀ hs.ne']
  constructor
  · intro h; rw [h,one_pow]
  intro h
  nlinarith [norm_nonneg u]

theorem unit_edge (hs : 0 < s) (x y : V) : UnitDir (edge s x y) ↔ ‖y-x‖ = s := by
  rw [← scaled_length hs,edge_scaled hs]

private theorem scaled_angle (hs : 0 < s) (hd : 0 < d) (u t : V) :
    ⟪s • u,d • t⟫_ℝ = s*d/2 ↔ ⟪u,t⟫_ℝ = 1/2 := by
  rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,
    show s*d/2 = s*d*(1/2) by ring,mul_right_inj' (mul_pos hs hd).ne']

theorem site_frame (hs : 0 < s) (hd : 0 < d)
    (a : y-x = s • u) (b : z-y = d • t) (c : w-z = s • v) :
    Site s d g x y z w ↔ Frame g u t v := by
  have l : x-y = s • (-u) := by rw [smul_neg,← a,neg_sub]
  have r : ⟪d • t,s • v⟫_ℝ = s*d/2 ↔ ⟪t,v⟫_ℝ = 1/2 := by
    rw [mul_comm s d,scaled_angle hd hs]
  rw [Site,Frame,a,b,c,l,scaled_length hs,scaled_length hd,scaled_length hs,
    scaled_angle hs hd,r,alkene_scale _ _ _ _ hd hs hs]

theorem site_iff (hs : 0 < s) (hd : 0 < d) (g : Geometry) (x y z w : V) :
    Site s d g x y z w ↔ Frame g (edge s x y) (edge d y z) (edge s z w) :=
  site_frame hs hd (edge_scaled hs ..).symm (edge_scaled hd ..).symm (edge_scaled hs ..).symm

/-- With a zero-site list the walk simply identifies its two boundary
edges. For every nonempty list the length tests are already forced. -/
theorem chain_walk (s d : ℝ) (hs : 0 < s) (hd : 0 < d) (gs : List Geometry)
    (x y z w : V) :
    Chain s d gs x y z w ↔ Walk s d gs (edge s x y) (edge s z w) (z-x) := by
  induction gs generalizing x y with
  | nil =>
    rw [Chain,walk_nil,sub_eq_zero]
    constructor
    · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
    rintro ⟨h,rfl⟩
    have a := congrArg (fun q : V => s • q) h
    dsimp only at a
    rw [edge_scaled hs,edge_scaled hs] at a
    exact ⟨rfl,sub_left_injective a⟩
  | cons g gs ih =>
    rw [Chain,walk_cons]
    constructor
    · rintro ⟨a,b,f,h⟩
      refine ⟨_,_,_,(site_iff hs hd ..).mp f,(ih a b).mp h,?_⟩
      rw [step,edge_scaled hs,edge_scaled hd]
      abel
    rintro ⟨t,v,r,f,h,e⟩
    let a := y + d • t
    let b := a + s • v
    have da : edge d y a = t := edge_add hd ..
    have ab : edge s a b = v := edge_add hs ..
    have zr : z-a = r := by
      rw [step,edge_scaled hs] at e
      unfold a
      linear_combination (norm := abel) e
    exact ⟨a,b,(site_iff hs hd ..).mpr (by rw [da,ab]; exact f),
      (ih a b).mpr (by rw [ab,zr]; exact h)⟩

theorem chain_walk_unit (s d : ℝ) (hs : 0 < s) (hd : 0 < d) (gs : List Geometry)
    (x y z w : V) :
    ‖y-x‖ = s ∧ Chain s d gs x y z w ↔
      UnitDir (edge s x y) ∧ Walk s d gs (edge s x y) (edge s z w) (z-x) := by
  rw [unit_edge hs,chain_walk s d hs hd]

/-- Fix any origin. Both the input and output edge vectors and the shift
between their initial points are prescribed. -/
theorem walk_chain (s d : ℝ) (hs : 0 < s) (hd : 0 < d) (gs : List Geometry)
    (u v r x : V) :
    Walk s d gs u v r ↔ Chain s d gs x (x+s • u) (x+r) (x+r+s • v) := by
  rw [chain_walk s d hs hd,edge_add hs,edge_add hs,add_sub_cancel_left]

theorem closes_chain (s d : ℝ) (hs : 0 < s) (hd : 0 < d) (gs : List Geometry) :
    Closes s d gs ↔ ∃ x y, Chain s d gs x y x y := by
  constructor
  · rintro ⟨u,h⟩
    have a := (walk_chain s d hs hd gs u u 0 0).mp h
    rw [add_zero] at a
    exact ⟨_,_,a⟩
  rintro ⟨x,y,h⟩
  rw [chain_walk s d hs hd,sub_self] at h
  exact ⟨_,h⟩

assert_kernel_only edge_scaled
assert_kernel_only edge_add
assert_kernel_only unit_edge
assert_kernel_only site_frame
assert_kernel_only site_iff
assert_kernel_only chain_walk
assert_kernel_only chain_walk_unit
assert_kernel_only walk_chain
assert_kernel_only closes_chain
end

/-! ## Shared atom indices and rational constraint rows -/

open Universal

/-- A sequence of pairs of coordinates, one pair per single bond,
including the final boundary pair. -/
def Trace (s d : ℝ) : List Geometry → (ℕ → Bool → V) → Prop
  | [], _ => True
  | g :: gs, p => Site s d g (p 0 false) (p 0 true) (p 1 false) (p 1 true) ∧
      Trace s d gs (fun i => p (i+1))

theorem chain_trace (s d : ℝ) (gs : List Geometry) (x y z w : V) :
    Chain s d gs x y z w ↔ ∃ p : ℕ → Bool → V, p 0 false = x ∧ p 0 true = y ∧
      p gs.length false = z ∧ p gs.length true = w ∧ Trace s d gs p := by
  induction gs generalizing x y with
  | nil =>
    rw [Chain]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨fun _ b => if b then y else x,rfl,rfl,rfl,rfl,trivial⟩
    rintro ⟨p,a,b,c,e,_⟩
    exact ⟨a.symm.trans c,b.symm.trans e⟩
  | cons g gs ih =>
    rw [Chain]
    constructor
    · rintro ⟨a,b,h,t⟩
      obtain ⟨p,pa,pb,pz,pw,ok⟩ := (ih a b).mp t
      let q : ℕ → Bool → V
        | 0, i => if i then y else x
        | n+1, i => p n i
      refine ⟨q,rfl,rfl,pz,pw,?_,ok⟩
      change Site s d g x y (p 0 false) (p 0 true)
      rwa [pa,pb]
    rintro ⟨p,rfl,rfl,a,b,h,t⟩
    exact ⟨_,_,h,(ih ..).mpr ⟨fun i => p (i+1),rfl,rfl,a,b,t⟩⟩

theorem Trace.congr {s d : ℝ} {gs : List Geometry} {p q : ℕ → Bool → V}
    (h : Trace s d gs p) (e : ∀ i, i ≤ gs.length → p i = q i) : Trace s d gs q := by
  induction gs generalizing p q with
  | nil => trivial
  | cons g gs ih =>
    rw [Trace] at h ⊢
    refine ⟨?_,ih h.2 (fun i hi => e (i+1) (Nat.succ_le_succ hi))⟩
    rw [← e 0 (by simp),← e 1 (by simp)]
    exact h.1

variable {I : Type}

/-- The dot rows use vectors pointing outwards from the middle atom. -/
def siteRows (s d : ℚ) (g : Geometry) (x y z w : I) : List (Constraint I) :=
  [.bond y x (.exactly s),.bond z y (.exactly d),.bond w z (.exactly s),
   .dot x y z (.exactly (-(s*d/2))),.dot y z w (.exactly (-(s*d/2))),.alkene x y z w g]

theorem site_rows_iff (s d : ℚ) (g : Geometry) (x y z w : I) (p : I → V) :
    (∀ c ∈ siteRows s d g x y z w, c.Holds p) ↔ Site s d g (p x) (p y) (p z) (p w) := by
  have a : ⟪p x-p y,p z-p y⟫_ℝ = -⟪p y-p x,p z-p y⟫_ℝ := by
    rw [← inner_neg_left,neg_sub]
  have b : ⟪p y-p z,p w-p z⟫_ℝ = -⟪p z-p y,p w-p z⟫_ℝ := by
    rw [← inner_neg_left,neg_sub]
  simp [siteRows,Constraint.Holds,Site,a,b]

def chainRows (s d : ℚ) : List Geometry → (ℕ → Bool → I) → List (Constraint I)
  | [], _ => []
  | g :: gs, a => siteRows s d g (a 0 false) (a 0 true) (a 1 false) (a 1 true) ++
      chainRows s d gs (fun i => a (i+1))

theorem chain_rows_iff (s d : ℚ) (gs : List Geometry) (a : ℕ → Bool → I) (p : I → V) :
    (∀ c ∈ chainRows s d gs a, c.Holds p) ↔ Trace s d gs (fun i b => p (a i b)) := by
  induction gs generalizing a with
  | nil => simp [chainRows,Trace]
  | cons g gs ih =>
    rw [chainRows,List.forall_mem_append,site_rows_iff,ih,Trace]

abbrev RingAtom (gs : List Geometry) := Fin gs.length × Bool

def ringAtom (gs : List Geometry) (hg : 0 < gs.length) (i : ℕ) (b : Bool) : RingAtom gs :=
  (⟨i % gs.length,Nat.mod_lt _ hg⟩,b)

def ringRows (s d : ℚ) (gs : List Geometry) (hg : 0 < gs.length) :=
  chainRows s d gs (ringAtom gs hg)

/-- One and the same pair of variables is used at the initial and
terminal single bond. No separate endpoint equations are needed. -/
theorem closes_rows (s d : ℚ) (hs : 0 < s) (hd : 0 < d)
    (gs : List Geometry) (hg : 0 < gs.length) :
    Closes s d gs ↔ ∃ p : RingAtom gs → V, ∀ c ∈ ringRows s d gs hg, c.Holds p := by
  rw [closes_chain _ _ (by exact_mod_cast hs) (by exact_mod_cast hd)]
  simp only [ringRows,chain_rows_iff]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨p,px,py,pz,pw,ok⟩ := (chain_trace ..).mp h
    refine ⟨fun a => p a.1.val a.2,ok.congr ?_⟩
    intro i hi
    funext b
    change p i b = p (i % gs.length) b
    rcases hi.eq_or_lt with rfl|lt
    · rw [Nat.mod_self]
      cases b
      · exact pz.trans px.symm
      exact pw.trans py.symm
    rw [Nat.mod_eq_of_lt lt]
  rintro ⟨p,h⟩
  refine ⟨p (ringAtom gs hg 0 false),p (ringAtom gs hg 0 true),(chain_trace ..).mpr
    ⟨fun i b => p (ringAtom gs hg i b),rfl,rfl,?_,?_,h⟩⟩ <;> simp [ringAtom]

/-- The pure closure formula deliberately omits the additional global
injectivity predicate in UniversalStereo.compile. -/
def closureFormula (s d : ℚ) (gs : List Geometry) (hg : 0 < gs.length) :
    Formula (Coord (RingAtom gs)) :=
  .all (ringRows s d gs hg) (fun c => c.compile position)

theorem closes_formula (s d : ℚ) (hs : 0 < s) (hd : 0 < d)
    (gs : List Geometry) (hg : 0 < gs.length) :
    Closes s d gs ↔ (closureFormula s d gs hg).Sat := by
  rw [closes_rows s d hs hd gs hg]
  simp only [closureFormula,Formula.Sat,Formula.holds_all,Constraint.compile_iff]
  constructor
  · rintro ⟨p,h⟩
    exact ⟨encode p,h⟩
  rintro ⟨ρ,h⟩
  exact ⟨decode ρ,h⟩

/-- The standard compiler also requires distinct atomic positions. Any
additional contact or separation rows use these same positions. -/
theorem compile_ring_iff (s d : ℚ) (gs : List Geometry) (hg : 0 < gs.length)
    (atoms : List (RingAtom gs)) (full : ∀ i, i ∈ atoms)
    (cs : List (Constraint (RingAtom gs))) :
    (compile atoms (ringRows s d gs hg ++ cs)).Sat ↔
      ∃ p : RingAtom gs → V, Function.Injective p ∧
        Trace s d gs (fun i b => p (ringAtom gs hg i b)) ∧ ∀ c ∈ cs, c.Holds p := by
  rw [existence_iff _ _ full]
  simp only [Realizes,List.forall_mem_append,ringRows,chain_rows_iff]

/-- Every closure obstruction survives the addition of global
injectivity, nonbonded contacts and segment separation rows. -/
theorem compile_forces_closure (s d : ℚ) (hs : 0 < s) (hd : 0 < d)
    (gs : List Geometry) (hg : 0 < gs.length)
    (atoms : List (RingAtom gs)) (full : ∀ i, i ∈ atoms)
    (cs : List (Constraint (RingAtom gs)))
    (h : (compile atoms (ringRows s d gs hg ++ cs)).Sat) : Closes s d gs := by
  obtain ⟨p,_,trace,_⟩ := (compile_ring_iff _ _ _ _ _ full _).mp h
  exact (closes_rows s d hs hd gs hg).mpr ⟨p,(chain_rows_iff ..).mpr trace⟩

assert_kernel_only chain_trace
assert_kernel_only Trace.congr
assert_kernel_only site_rows_iff
assert_kernel_only chain_rows_iff
assert_kernel_only closes_rows
assert_kernel_only closes_formula
assert_kernel_only compile_ring_iff
assert_kernel_only compile_forces_closure
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal
