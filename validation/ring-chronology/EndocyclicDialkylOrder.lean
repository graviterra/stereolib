import EndocyclicOppositeAlkyl

/-! Every saturated pendant against a methylene ring with a saturated
carbon substituent on the opposite alkene end, under fresh endpoint rooting. -/
namespace EndocyclicDialkylOrder
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand RingEndocyclicCoreCut
open PartnerCorridorOrders PartnerSortedContexts EndocyclicAlkylBranch EndocyclicOppositeAlkyl
open MethyleneOpening OpeningPriorityCertificate EndocyclicAlkylTree
open private carbon one extend_add extend_head shorter_head h_key from MethyleneOpening
open private stack instTransCmpTableCompareTable from TetraStereo.Engine.RingRationalLigand
open private stack_perm from PartnerCopyCorridor
open private observed from SaturatedCarbonProfiles
open private degree nextRow root from EndocyclicAlkylTree
open private recognize from ExpandedMethylene
open private spacer_two from EndocyclicAlkylBranch
attribute [local instance] instTransCmpTableCompareTable

inductive Tip where
  | methyl | methine | quaternary (b c e : Fin 4)

def Tip.carbons : Tip → Fin 4
  | .methyl => 0 | .methine => 2 | .quaternary .. => 3

def Tip.Shape (s : Tip) (x : Table) : Prop :=
  match s with
  | .quaternary b c e => x.take 3 = competing b c e
  | _ => x.take 2 = shell s.carbons

private theorem two (s : Tip) {x} (shape : s.Shape x) : x.take 2 = shell s.carbons := by
  cases s with
  | methyl | methine => exact shape
  | quaternary b c e =>
    have h := congrArg (List.take 2) (show x.take 3 = competing b c e from shape)
    simp only [List.take_take,show min 2 3 = 2 by decide] at h
    rw [h]; change (stack 6 [shell b,shell c,shell e]).take (1+1) = _
    rw [stack_take]
    have ht (i : Fin 4) : (shell i).take 1 = carbon := by fin_cases i <;> rfl
    simp only [List.map_cons,List.map_nil,ht]; rfl

private theorem return_two {x : Table} {a} (rows : x.take 3 = returning a) : x.take 2 = shell 3 := by
  have h := congrArg (List.take 2) rows
  simp only [List.take_take,show min 2 3 = 2 by decide] at h
  rw [h]; fin_cases a <;> rfl

private theorem shell_head (i : Fin 4) : (shell i).take 1 = carbon := by fin_cases i <;> rfl

private theorem degrees : ∀ i j : Fin 4, j < i →
    compareTable (shell i) (shell j) = .gt ∧ occurrences 6 (shell i) ≠ occurrences 6 (shell j) := by decide +kernel

private theorem unequal {x y : Table} {i j : Fin 4} (hx : x.take 2 = shell i)
    (hy : y.take 2 = shell j) (different : i ≠ j) (k d : Nat) :
    compareTable ((extend k x).take (d+1)) ((extend k y).take (d+1)) =
      if d < k+1 then .eq else if j < i then .gt else .lt := by
  have greater {u v : Table} {s t : Fin 4} (a : u.take 2 = shell s) (b : v.take 2 = shell t) (h : t < s) :
      FirstGreater 6 1 u v := by
    obtain ⟨cmp,cnt⟩ := degrees s t h
    refine ⟨((shorter_head a).trans (shell_head s)).trans ((shorter_head b).trans (shell_head t)).symm,?_,?_⟩
    · change compareTable (u.take 2) (v.take 2) = .gt
      rwa [a,b]
    · change occurrences 6 (u.take 2) ≠ occurrences 6 (v.take 2)
      rwa [a,b]
  by_cases h : j < i
  · rw [if_pos h]
    simpa only [Nat.add_comm 1 k] using observed (transfer (greater hx hy h) k) d
  · have h' : i < j := lt_of_le_of_ne (le_of_not_gt h) different
    rw [if_neg h,Std.OrientedCmp.eq_swap (cmp := compareTable) (a := (extend k x).take _),
      observed (transfer (greater hy hx h') k) d,Nat.add_comm 1 k]
    split <;> rfl

/-- k methylenes on the ring, n on the pendant, before their respective
return and first non-methylene carbon. d is the zero-based sphere index. -/
def orderAt (a : Fin 4) (s : Tip) (k n d : Nat) : Ordering :=
  if k < n then if d < k+1 then .eq else .gt
  else if n < k then if d < n+1 then .eq else if s.carbons < 1 then .gt else .lt
  else match s with
    | .quaternary b c e => if d < k+2 then .eq else if wins a b c e then .gt else .lt
    | _ => if d < k+1 then .eq else .gt

theorem profiles {x y : Table} {a s} (rx : x.take 3 = returning a) (sy : Tip.Shape s y) (k n d : Nat) :
    compareTable ((extend k x).take (d+1)) ((extend n y).take (d+1)) = orderAt a s k n d := by
  have xr := return_two rx
  have yp := two s sy
  rcases lt_trichotomy k n with early|rfl|late
  · let g := n-(k+1)
    have hn : n = k+(g+1) := by dsimp [g]; omega
    have tail := spacer_two ((shorter_head yp).trans (shell_head s.carbons)) g
    unfold orderAt
    rw [if_pos early,hn,extend_add k (g+1),unequal xr tail (by decide)]
    simp
  · cases s with
    | quaternary b c e => simpa [orderAt] using EndocyclicOppositeAlkyl.profile rx sy k d
    | methyl => simpa [orderAt,Tip.carbons] using unequal xr yp (by decide) k d
    | methine => simpa [orderAt,Tip.carbons] using unequal xr yp (by decide) k d
  · let g := k-(n+1)
    have hk : k = n+(g+1) := by dsimp [g]; omega
    have tail := spacer_two ((shorter_head xr).trans (shell_head 3)) g
    have ne : (1 : Fin 4) ≠ s.carbons := by cases s <;> simp [Tip.carbons]
    unfold orderAt
    rw [if_neg (by omega : ¬ k < n),if_pos late,hk,extend_add n (g+1)]
    exact unequal tail yp ne n d

structure Signature (m : RawMolecule) (t : Tree) where
  spacers : Nat
  kind : Tip
  tip : Tree
  walk : peel? m spacers t = some tip
  rows : kind.Shape (nuclear m 2 tip)

def inspect {m t} (p : Alkyl m t) : Signature m t :=
  match p with
  | .methyl z perm hh hi hj => by
    exact ⟨0,.methyl,_,rfl,(nuclear_prefix m (d := 1) (f := 2) (by decide) _).trans (nextRow (.methyl z perm hh hi hj))⟩
  | .methylene z perm a hh hj => by
    let inner := inspect a
    exact ⟨inner.spacers+1,inner.kind,inner.tip,by simp [peel?,recognize z perm hh hj (root a).2,inner.walk],inner.rows⟩
  | .methine z perm a b hh => by
    exact ⟨0,.methine,_,rfl,(nuclear_prefix m (d := 1) (f := 2) (by decide) _).trans (nextRow (.methine z perm a b hh))⟩
  | .quaternary z perm a b c => by
    refine ⟨0,.quaternary (degree a) (degree b) (degree c),_,rfl,?_⟩
    change (nuclear m 2 _).take 3 = _
    rw [nuclear_prefix m (d := 2) (by decide),nuclear,z,stack_perm (perm.map (nuclear m 1))]
    simp only [List.map_cons,List.map_nil,nextRow a,nextRow b,nextRow c]
    rfl

private theorem widen {x y : Table} {s : Tip} (sub : x.take 3 = y) (h : s.Shape y) : s.Shape x := by
  subst y
  cases s <;> simp only [Tip.Shape,List.take_take,min_self,show min 2 3 = 2 by decide] at * <;> assumption

/-- The intact pendant can be any rooted hydrogen-complete alkyl tree.
Only the first shell of the alkyl group on the opposite end is required. -/
theorem classified {m r u p k a} (walk : peel? m k r = some u) (far : nuclear m 2 u = returning a)
    (pendant : Alkyl m p) (d : Nat) :
    compareTable (nuclear m d r) (nuclear m d p) =
      orderAt a (inspect pendant).kind k (inspect pendant).spacers d := by
  let s := inspect pendant
  let f := d+2+k+s.spacers
  let fr := f-k
  let fp := f-s.spacers
  have lowR : 2 ≤ fr := by dsimp [fr,f]; omega
  have lowP : 2 ≤ fp := by dsimp [fp,f]; omega
  have er : f = fr+k := by dsimp [fr,f]; omega
  have ep : f = fp+s.spacers := by dsimp [fp,f]; omega
  have ringRows := (nuclear_prefix m (d := 2) lowR u).trans far
  have armRows := widen (nuclear_prefix m (d := 2) lowP s.tip) s.rows
  have horizon : d ≤ f := by dsimp [f]; omega
  have ringCut := nuclear_prefix m horizon r
  have armCut := nuclear_prefix m horizon p
  rw [er,peel_rows walk] at ringCut
  rw [ep,peel_rows s.walk] at armCut
  rw [← ringCut,← armCut]
  exact profiles ringRows armRows k s.spacers d

end EndocyclicDialkylOrder
assert_kernel_only EndocyclicDialkylOrder.classified
