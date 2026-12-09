import TetraStereo.Engine.RingMancudeConstitution

namespace AlkeneNetworkSwitching

structure Network (V E : Type) where
  left : E → V
  right : E → V

variable {V E : Type} (g : Network V E)

/-- The paired molecular subunits are the vertices. A port matching across an
alkene is one bit on its edge. An edge can be traversed in either direction. -/
inductive Walk : V → V → Type where
  | stay (u) : Walk u u
  | forward {r} (e : E) : Walk r (g.left e) → Walk r (g.right e)
  | backward {r} (e : E) : Walk r (g.right e) → Walk r (g.left e)

def Walk.value {g : Network V E} (x : E → Bool) : {u v : V} → Walk g u v → Bool
  | _, _, .stay _ => false
  | _, _, .forward e p => xor (p.value x) (x e)
  | _, _, .backward e p => xor (p.value x) (x e)

def switch (x : E → Bool) (s : V → Bool) (e : E) : Bool :=
  xor (xor (s (g.left e)) (x e)) (s (g.right e))

private theorem extend_forward (a b c d f : Bool) :
    xor (xor (xor a b) c) (xor (xor c d) f) = xor (xor a (xor b d)) f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide

private theorem extend_backward (a b c d f : Bool) :
    xor (xor (xor a b) c) (xor (xor f d) c) = xor (xor a (xor b d)) f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> decide

theorem walk_switch (x : E → Bool) (s : V → Bool) {u v : V} (p : Walk g u v) :
    p.value (switch g x s) = xor (xor (s u) (p.value x)) (s v) := by
  induction p with
  | stay => simp [Walk.value]
  | forward e p ih =>
    simp only [Walk.value, ih, switch]
    apply extend_forward
  | backward e p ih =>
    simp only [Walk.value, ih, switch]
    apply extend_backward

variable {root : V} (paths : (v : V) → Walk g root v)

/-- Follow a root path, this edge, and the reverse of the other root path. -/
def signature (x : E → Bool) (e : E) : Bool :=
  switch g x (fun v => (paths v).value x) e

theorem signature_switch (x : E → Bool) (s : V → Bool) :
    signature g paths (switch g x s) = signature g paths x := by
  funext e
  simp only [signature, walk_switch, switch]
  cases s root <;> cases s (g.left e) <;> cases s (g.right e) <;>
    cases (paths (g.left e)).value x <;> cases (paths (g.right e)).value x <;> cases x e <;> decide

/-- The difference of the two path readings gives the required exchanges. -/
theorem recover_switch (x y : E → Bool) (h : signature g paths x = signature g paths y) :
    y = switch g x (fun v => xor ((paths v).value x) ((paths v).value y)) := by
  funext e
  have he := congrFun h e
  simp only [signature, switch] at he ⊢
  generalize (paths (g.left e)).value x = a at *
  generalize (paths (g.right e)).value x = b at *
  generalize (paths (g.left e)).value y = c at *
  generalize (paths (g.right e)).value y = d at *
  revert he
  cases a <;> cases b <;> cases c <;> cases d <;> cases x e <;> cases y e <;> decide

theorem signature_complete (x y : E → Bool) :
    signature g paths x = signature g paths y ↔ ∃ s, y = switch g x s := by
  constructor
  · intro h
    exact ⟨_, recover_switch g paths x y h⟩
  · rintro ⟨s,rfl⟩
    exact (signature_switch g paths x s).symm

/-- With a configured reference hub, equivalence also requires agreement on
the open paths to the other hubs whose copy exchange is forbidden. -/
theorem pinned_complete (pinned : V → Prop) (hr : pinned root) (x y : E → Bool) :
    (signature g paths x = signature g paths y ∧
      ∀ v, pinned v → (paths v).value x = (paths v).value y) ↔
    ∃ s, (∀ v, pinned v → s v = false) ∧ y = switch g x s := by
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨_, ?_, recover_switch g paths x y h⟩
    intro v hv
    simp [hp v hv]
  · rintro ⟨s,hs,rfl⟩
    refine ⟨(signature_switch g paths x s).symm, ?_⟩
    intro v hv
    simp [walk_switch, hs root hr, hs v hv]

theorem theta_relation (a b c : Bool) :
    xor (xor a b) (xor b c) = xor a c := by cases a <;> cases b <;> cases c <;> decide

/-- Choosing one marked copy at each hub supplies the same switch bits at
all of its ports. Every cycle signature is then readable directly from E/Z. -/
theorem hub_isotope_readout (frames : E → Bool) (marked : V → Bool) :
    signature g paths (switch g frames marked) = signature g paths frames :=
  signature_switch g paths frames marked

assert_kernel_only walk_switch
assert_kernel_only signature_complete
assert_kernel_only pinned_complete
assert_kernel_only theta_relation
assert_kernel_only hub_isotope_readout

/-- Exhaust the seven local binary frames of the distinguishable three-spoke cage.
The three alkene bits are stored together as an integer from 0 to 7. -/
private structure Theta where
  l0 : Bool
  l1 : Bool
  r0 : Bool
  r1 : Bool
  frames : Nat

private def thetaStates : List Theta := do
  let l0 ← [false,true]
  let l1 ← [false,true]
  let r0 ← [false,true]
  let r1 ← [false,true]
  let frames ← List.range 8
  return ⟨l0,l1,r0,r1,frames⟩

private def thetaCode (t : Theta) (l r : Bool) : Nat :=
  let hands := [if l then t.l1 else t.l0, if l then t.l0 else t.l1,
                if r then t.r1 else t.r0, if r then t.r0 else t.r1]
  let handCode := hands.foldl (fun n h => 2*n + h.toNat) 0
  8 * handCode + (if xor l r then 7 - t.frames else t.frames)

private def orbitCode (t : Theta) : Nat :=
  min (min (thetaCode t false false) (thetaCode t true false))
      (min (thetaCode t false true) (thetaCode t true true))

private def reflected (t : Theta) : Theta := ⟨!t.l0,!t.l1,!t.r0,!t.r1,t.frames⟩

set_option maxRecDepth 8192 in
theorem theta_configurations :
    (thetaStates.map orbitCode).eraseDups.length = 40 ∧
    ((thetaStates.filter (fun t => orbitCode t == orbitCode (reflected t))).map orbitCode).eraseDups.length = 8 := by
  decide

assert_kernel_only theta_configurations

/-- Leave all four bridgehead hands and the first spoke unspecified. The
relative frame of spokes B and C remains invariant under both hub exchanges. -/
private def bcClasses (agree : Bool) : List Nat :=
  ((thetaStates.filter (fun t => (t.frames.testBit 1 == t.frames.testBit 0) == agree)).map orbitCode).eraseDups

set_option maxRecDepth 8192 in
theorem partial_observations_partition_cage :
    (bcClasses true).length = 20 ∧ (bcClasses false).length = 20 ∧
    (bcClasses true).all (fun c => !(bcClasses false).contains c) = true := by decide

assert_kernel_only partial_observations_partition_cage

open TetraStereo.OneCenter TetraStereo.Engine

/-- The same C46 skeleton as the four coordinate files. Construct every arm from its
bridgehead, keeping the terminal carrier indices for the molecular comparisons. -/
private def cage (marks : List Nat) : RawMolecule × List (Nat × Nat × Nat) := Id.run do
  let mut bonds : List RawBond := []
  let mut trials := []
  let mut next := 10
  for i in [:3] do
    let p := 4 + 2*i
    bonds := ⟨p,p+1,.double⟩ :: bonds
    for side in [:2] do
      let k := if side == 0 then 3+i else 4
      let a := next+k-2
      for j in [:2] do
        let path := [2*side+j] ++ (List.range (k-1)).map (next+·) ++ [p+side]
        bonds := bonds ++ (path.zip path.tail).map fun (u,v) => ⟨u,v,.single⟩
        next := next+k-1
      trials := trials ++ [(p+side,a,a+k-1)]
  let atoms := (List.range next).map fun i =>
    if marks.contains i then ({element := .C, isotope? := some 13} : AtomSpec) else .aliphatic .C
  return (({atoms,bonds} : RawMolecule).withExplicitHydrogens, trials)

private def verify (marks : List Nat) (left right : Ordering) : IO Unit := do
  let (mol,trials) := cage marks
  let some prepared := RingMancudeConstitution.prepare? mol | throw (IO.userError "cage")
  for (p,a,b) in trials do
    let even := p % 2 == 0
    for hist in [[p], [if even then p+1 else p-1,p]] do
      let want := if even then left else right
      unless prepared.rank? hist a b == some want do
        throw (IO.userError s!"unexpected molecular rank at {p} for {marks}")

#eval show IO Unit from do
  verify [] .eq .eq
  verify [0] .gt .eq
  verify [0,2] .gt .gt
  verify [1,2] .lt .gt

end AlkeneNetworkSwitching
