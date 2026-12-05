import TetraStereo.Engine.RingDonorDepth

/-! Resolution of a tetrahedral donor with one pair of constitutionally
equivalent ligands, and propagation of the result to enclosing donors. -/
namespace TetraStereo.Engine.RingDonorPropagation
open OneCenter RingAlkeneDonors RingRetainedStereoDecision
open private Site.labels? rayOrder? packProfile RingAlkeneDonors.profile? Forest.entries from TetraStereo.Engine.RingAlkeneDonors
open private RingDonorTraversal.cmp rank rayOrder_decompose orders_move from TetraStereo.Engine.RingDonorTraversal

/-- The two singleton rays can lie on either side of the pair or both on the
same side. Their absolute constitutional ranks and the atom numbers are free. -/
structure Fork where
  high : Ray
  low : Ray
  left : Ray
  right : Ray
  singletons : low.priority < high.priority
  equalRank : left.priority = right.priority
  apartHigh : left.priority ≠ high.priority
  apartLow : left.priority ≠ low.priority
  different : left.atom ≠ right.atom

def Fork.rays (f : Fork) := [f.high,f.low,f.left,f.right]

def Fork.order (f : Fork) (leftFirst : Bool) : List Nat :=
  let a := if leftFirst then f.left.atom else f.right.atom
  let b := if leftFirst then f.right.atom else f.left.atom
  if f.high.priority < f.left.priority then [a,b,f.high.atom,f.low.atom]
  else if f.low.priority < f.left.priority then [f.high.atom,a,b,f.low.atom]
  else [f.high.atom,f.low.atom,a,b]

private theorem cmp_self (cs : List ArmProfile) (rev : Bool) (a : Ray) :
    RingDonorTraversal.cmp cs rev a a = some .eq := by simp [RingDonorTraversal.cmp]

private theorem cmp_strict {cs : List ArmProfile} {rev : Bool} {a b : Ray} (h : b.priority < a.priority) :
    RingDonorTraversal.cmp cs rev a b = some .gt ∧ RingDonorTraversal.cmp cs rev b a = some .lt := by
  simp [RingDonorTraversal.cmp,ne_of_gt h,ne_of_lt h,compare_gt_iff_gt.mpr h,compare_lt_iff_lt.mpr h]

/-- The table of four ranks is total as soon as the tied pair has reciprocal
comparisons. A pair that stays tied produces an unassigned donor. -/
private theorem fork_order (f : Fork) (cs : List ArmProfile) (rev : Bool) (o : Ordering)
    (ab : RingDonorTraversal.cmp cs rev f.left f.right = some o) (ba : RingDonorTraversal.cmp cs rev f.right f.left = some o.swap) :
    rayOrder? cs rev f.rays = some (match o with
      | .eq => none | .gt => some (f.order true) | .lt => some (f.order false)) := by
  obtain ⟨hl,lh⟩ := cmp_strict (cs := cs) (rev := rev) f.singletons
  have eq := f.equalRank
  have ah := f.apartHigh
  have al := f.apartLow
  have sh := f.singletons
  rw [rayOrder_decompose]
  rcases lt_or_gt_of_ne ah with under | above
  · rcases lt_or_gt_of_ne al with bottom | middle
    · obtain ⟨ha,ah'⟩ := cmp_strict (cs := cs) (rev := rev) under
      obtain ⟨hb,bh⟩ := cmp_strict (cs := cs) (rev := rev) (eq ▸ under)
      obtain ⟨la,al'⟩ := cmp_strict (cs := cs) (rev := rev) bottom
      obtain ⟨lb,bl⟩ := cmp_strict (cs := cs) (rev := rev) (eq ▸ bottom)
      cases o <;> simp only [Fork.rays,rank,List.mapM_cons,List.mapM_nil,cmp_self,ab,ba,
        hl,lh,ha,ah',hb,bh,la,al',lb,bl,Fork.order,if_neg (not_lt_of_ge under.le),
        if_neg (not_lt_of_ge bottom.le)] <;> rfl'
    · obtain ⟨ha,ah'⟩ := cmp_strict (cs := cs) (rev := rev) under
      obtain ⟨hb,bh⟩ := cmp_strict (cs := cs) (rev := rev) (eq ▸ under)
      obtain ⟨al',la⟩ := cmp_strict (cs := cs) (rev := rev) middle
      obtain ⟨bl,lb⟩ := cmp_strict (cs := cs) (rev := rev) (eq ▸ middle)
      cases o <;> simp only [Fork.rays,rank,List.mapM_cons,List.mapM_nil,cmp_self,ab,ba,
        hl,lh,ha,ah',hb,bh,la,al',lb,bl,Fork.order,if_neg (not_lt_of_ge under.le),
        if_pos middle] <;> rfl'
  · have aboveLow := lt_trans sh above
    obtain ⟨ah',ha⟩ := cmp_strict (cs := cs) (rev := rev) above
    obtain ⟨bh,hb⟩ := cmp_strict (cs := cs) (rev := rev) (eq ▸ above)
    obtain ⟨al',la⟩ := cmp_strict (cs := cs) (rev := rev) aboveLow
    obtain ⟨bl,lb⟩ := cmp_strict (cs := cs) (rev := rev) (eq ▸ aboveLow)
    cases o <;> simp only [Fork.rays,rank,List.mapM_cons,List.mapM_nil,cmp_self,ab,ba,
      hl,lh,ha,ah',hb,bh,la,al',lb,bl,Fork.order,if_pos above] <;> rfl'

private theorem bits_self (xs : List Bool) : RingSeededPairs.compareBits xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [RingSeededPairs.compareBits,ih]

/-- Even multiple tied reference choices cannot separate a profile from itself. -/
theorem decide_self (x : ArmProfile) (rev : Bool) : decide? x x rev = some ⟨none,0⟩ := by
  have same : fourB? x x rev = some 0 := by
    rcases RingRetainedReferenceGroup.references_cases x.hits rev with hs | ⟨s,hs⟩ | hs <;>
      simp [fourB?,hs,RingRetainedStereoRefinement.pairSign,bits_self]
  simp [decide?,RingRetainedUnitPass.signed,Std.ReflCmp.compare_self,same,
    seedSign,bits_self,fixedResult,CentresRing.PairList.combine]

/-- Each profile is read in the slot actually used by the local comparator. -/
def Supplied (cs : List ArmProfile) (a : Ray) (x : ArmProfile) : Prop :=
  ∃ i, a.child = some i ∧ cs[i]? = some x

private theorem cmp_pair {cs : List ArmProfile} {a b : Ray} {x y : ArmProfile}
    (eq : a.priority = b.priority) (diff : a.atom ≠ b.atom)
    (sx : Supplied cs a x) (sy : Supplied cs b y) (rev : Bool) :
    RingDonorTraversal.cmp cs rev a b = (if rev then decide? x.reflect y.reflect true else decide? x y false).map
      (fun v => compare v.score 0) := by
  obtain ⟨i,hi,xi⟩ := sx
  obtain ⟨j,hj,yj⟩ := sy
  cases rev <;> simp [RingDonorTraversal.cmp,eq,diff,hi,hj,xi,yj,Option.map_eq_bind]

private theorem perm_order (cs : List ArmProfile) (rev : Bool) {rs ts : List Ray} (perm : rs.Perm ts) :
    rayOrder? cs rev rs = rayOrder? cs rev ts := by
  have slots (i : Nat) : Option.Rel RingDonorTraversal.Same cs[i]? cs[id i]? := by
    cases h : cs[i]? with
    | none => simp [h]
    | some x => exact (by simpa only [id_eq,h] using
        (Option.Rel.some (show RingDonorTraversal.Same x x from ⟨rfl,.refl _,rfl,rfl,rfl,rfl,rfl⟩)))
  have move (a : Ray) : RingDonorTraversal.moveRay id a = a := by
    cases a
    simp [RingDonorTraversal.moveRay]
  apply orders_move id cs cs slots rev rs ts
  rw [show rs.map (RingDonorTraversal.moveRay id) = rs from (List.map_congr_left (fun a _ => move a)).trans (List.map_id _)]
  exact perm

/-- Indistinguishable profiles, including any permutation of reference hits,
give an unassigned site for every geometry and input enumeration. -/
theorem unassigned {f : Fork} {cs : List ArmProfile} {x y : ArmProfile}
    (sx : Supplied cs f.left x) (sy : Supplied cs f.right y) (same : RingDonorTraversal.Same x y)
    {rs : List Ray} (perm : rs.Perm f.rays) (read : Hands) :
    Site.labels? read cs (.dependent rs) = some none := by
  have tie (a b : ArmProfile) (rel : RingDonorTraversal.Same a b) (rev : Bool) :
      decide? a b rev = some ⟨none,0⟩ ∧ decide? b a rev = some ⟨none,0⟩ := by
    have refl : RingDonorTraversal.Same b b := ⟨rfl,.refl _,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨(rel.decide refl rev).trans (decide_self b rev),(refl.decide rel rev).trans (decide_self b rev)⟩
  have ord (rev : Bool) : rayOrder? cs rev rs = some none := by
    rw [perm_order cs rev perm]
    apply fork_order f cs rev .eq
    · rw [cmp_pair f.equalRank f.different sx sy]
      cases rev <;> simp [tie x y same,tie x.reflect y.reflect same.reflect]
    · rw [cmp_pair f.equalRank.symm f.different.symm sy sx]
      cases rev <;> simp [tie x y same,tie x.reflect y.reflect same.reflect]
  simp [Site.labels?,ord]

/-- Strictly greater unit class at the left head resolves the complete frame in
the same order on reflection, for any profiles on its other occurrences. -/
theorem assigned {f : Fork} {cs : List ArmProfile} {x y : ArmProfile}
    (sx : Supplied cs f.left x) (sy : Supplied cs f.right y) (gt : y.unit.value < x.unit.value)
    {rs : List Ray} (perm : rs.Perm f.rays) (read : Hands) :
    Site.labels? read cs (.dependent rs) =
      (read (f.order true)).map (fun h => some (.chiral h,.chiral h.swap)) := by
  have ord (rev : Bool) : rayOrder? cs rev rs = some (some (f.order true)) := by
    rw [perm_order cs rev perm]
    apply fork_order f cs rev .gt
    · rw [cmp_pair f.equalRank f.different sx sy]
      have hr : y.reflect.unit.value < x.reflect.unit.value := gt
      cases rev <;> simp [RingDonorDepth.leading_unit gt.ne',RingDonorDepth.leading_unit hr.ne',gt,hr] <;> decide
    · rw [cmp_pair f.equalRank.symm f.different.symm sy sx]
      have hr : y.reflect.unit.value < x.reflect.unit.value := gt
      cases rev <;> simp [RingDonorDepth.leading_unit gt.ne,RingDonorDepth.leading_unit hr.ne,
        not_lt_of_ge gt.le,not_lt_of_ge hr.le] <;> decide
  cases h : read (f.order true) with
  | none => simp [Site.labels?,ord,h]
  | some hand => cases hand <;> simp [Site.labels?,ord,h,RS.swap]

/-- A local frame with the two competing profiles stored first. The physical
ray list may be in any order. -/
structure Frame where
  fork : Fork
  list : List Ray
  perm : list.Perm fork.rays
  leftSlot : fork.left.child = some 0
  rightSlot : fork.right.child = some 1

private def Frame.enclose (f : Frame) (sh de : Nat) (arm sister : Tree) (tail : Forest) : Tree :=
  .node (.dependent f.list) (.cons sh de arm (.cons sh de sister tail))

private def tailProfiles (read : Hands) (fuel : Nat) (tail : Forest) : Option (List ArmProfile) :=
  (Forest.entries tail).mapM fun (s,d,t) => RingAlkeneDonors.profile? read fuel s d t

private theorem enclose_profile (f : Frame) (sh de cs cd fuel : Nat) (a b : Tree)
    (tail : Forest) (read : Hands) (x y : ArmProfile) (rest : List ArmProfile)
    (hx : RingAlkeneDonors.profile? read fuel cs cd a = some x) (hy : RingAlkeneDonors.profile? read fuel cs cd b = some y)
    (ht : tailProfiles read fuel tail = some rest) :
    RingAlkeneDonors.profile? read (fuel+1) sh de (f.enclose cs cd a b tail) =
      (Site.labels? read (x::y::rest) (.dependent f.list)).map (packProfile sh de (x::y::rest)) := by
  unfold tailProfiles at ht
  simp [Frame.enclose,RingAlkeneDonors.profile?,Forest.entries,List.mapM_cons,hx,hy,ht,Option.map_eq_bind]

private theorem Frame.supplies (f : Frame) (x y : ArmProfile) (tail : List ArmProfile) :
    Supplied (x::y::tail) f.fork.left x ∧ Supplied (x::y::tail) f.fork.right y :=
  ⟨⟨0,f.leftSlot,rfl⟩,⟨1,f.rightSlot,rfl⟩⟩

/-- Two complete profiles have been computed by the occurrence evaluator.
The previously unassigned head now has a positive unit class. -/
def Activated (oldRead newRead : Hands) (fuel sh de : Nat) (old new : Tree) : Prop :=
  ∃ x y, RingAlkeneDonors.profile? oldRead fuel sh de old = some x ∧ RingAlkeneDonors.profile? newRead fuel sh de new = some y ∧
    x.unit.value = 0 ∧ 0 < y.unit.value

/-- Evidence for extending a path by one actual pair of occurrence trees.
The sister has the baseline arm's complete profile in each traversal.
The remaining children may have different profiles before and after the edit. -/
structure Extension (oldRead newRead : Hands) (fuel cs cd : Nat) (old : Tree) where
  frame : Frame
  oldSister : Tree
  newSister : Tree
  oldRest : Forest
  newRest : Forest
  sisters : ∀ x, RingAlkeneDonors.profile? oldRead fuel cs cd old = some x →
    ∃ y z, RingAlkeneDonors.profile? oldRead fuel cs cd oldSister = some y ∧
      RingAlkeneDonors.profile? newRead fuel cs cd newSister = some z ∧ RingDonorTraversal.Same x y ∧ RingDonorTraversal.Same x z
  oldTail : ∃ rest, tailProfiles oldRead fuel oldRest = some rest
  newTail : ∃ rest, tailProfiles newRead fuel newRest = some rest
  geometry : ∃ h, newRead (frame.fork.order true) = some h

/-- A single valid enclosing fork upgrades either an r/s or an R/S input
to an uppercase descriptor. The signed hand is read in the resolved order. -/
theorem extend {r s k cs cd a b} (e : Extension r s k cs cd a)
    (input : Activated r s k cs cd a b) (sh de : Nat) :
    let old := e.frame.enclose cs cd a e.oldSister e.oldRest
    let new := e.frame.enclose cs cd b e.newSister e.newRest
    ∃ x y, RingAlkeneDonors.profile? r (k+1) sh de old = some x ∧ RingAlkeneDonors.profile? s (k+1) sh de new = some y ∧
      x.unit.value = 0 ∧ y.unit.value = 2 := by
  obtain ⟨x,y,hx,hy,zero,pos⟩ := input
  obtain ⟨u,v,hu,hv,same,stable⟩ := e.sisters x hx
  obtain ⟨tail₁,h₁⟩ := e.oldTail
  obtain ⟨tail₂,h₂⟩ := e.newTail
  obtain ⟨hand,geom⟩ := e.geometry
  obtain ⟨ax,au⟩ := e.frame.supplies x u tail₁
  obtain ⟨ay,av⟩ := e.frame.supplies y v tail₂
  have gt : v.unit.value < y.unit.value := by rw [← stable.unit,zero]; exact pos
  have old := enclose_profile e.frame sh de cs cd k _ _ _ _ _ _ _ hx hu h₁
  have new := enclose_profile e.frame sh de cs cd k _ _ _ _ _ _ _ hy hv h₂
  rw [unassigned ax au same e.frame.perm] at old
  rw [assigned ay av gt e.frame.perm,geom] at new
  exact ⟨_,_,old,new,rfl,rfl⟩

/-- Each constructor adds a complete enclosing occurrence, using the same
profile evaluation as the executable comparison. -/
inductive Path (r s : Hands) : Nat → Nat → Nat → Nat → Tree → Tree → Prop where
  | seed {k sh de a b} (changed : Activated r s k sh de a b) : Path r s 0 k sh de a b
  | fork {n k cs cd a b} (inner : Path r s n k cs cd a b) (e : Extension r s k cs cd a)
      (sh de : Nat) : Path r s (n+1) (k+1) sh de
        (e.frame.enclose cs cd a e.oldSister e.oldRest) (e.frame.enclose cs cd b e.newSister e.newRest)

/-- Independent of the number of enclosing forks and of the position of the
incoming ray. Every nonempty extension has unit class two on its edited side. -/
theorem propagate {r s n k sh de a b} (p : Path r s n k sh de a b) :
    ∃ x y, RingAlkeneDonors.profile? r k sh de a = some x ∧ RingAlkeneDonors.profile? s k sh de b = some y ∧
      x.unit.value = 0 ∧ 0 < y.unit.value ∧ (0 < n → y.unit.value = 2) := by
  induction p with
  | seed base =>
    obtain ⟨x,y,hx,hy,hz,hp⟩ := base
    exact ⟨x,y,hx,hy,hz,hp,by omega⟩
  | fork inner e sh de ih =>
    obtain ⟨x,y,hx,hy,hz,hp,_⟩ := ih
    obtain ⟨u,v,hu,hv,zero,two⟩ := extend e ⟨x,y,hx,hy,hz,hp⟩ sh de
    exact ⟨u,v,hu,hv,zero,by omega,fun _ => two⟩

private def leafProfile (sh de : Nat) (h : RS) :=
  packProfile sh de [] (some (.chiral h,.chiral h.swap))

/-- An opposite pair of terminal uppercase hands reaches the fixed-reference
comparison in both directions. Reflection reverses its ordering. -/
theorem opposite_leaf (sh de : Nat) (h : RS) :
    decide? (leafProfile sh de h) (leafProfile sh de h.swap) false =
        some ⟨some .fixedPair,if h = .R then 2 else -2⟩ ∧
    decide? (leafProfile sh de h).reflect (leafProfile sh de h.swap).reflect true =
        some ⟨some .fixedPair,if h = .R then -2 else 2⟩ := by
  cases h <;> constructor <;> rfl'

/-- The bottom fork becomes pseudoasymmetric when the two opposite carrier
orders give opposite geometric hands. -/
theorem opposite_labels {f : Fork} {cs : List ArmProfile} {sh de : Nat} {h : RS}
    (left : Supplied cs f.left (leafProfile sh de h))
    (right : Supplied cs f.right (leafProfile sh de h.swap))
    {rs : List Ray} (perm : rs.Perm f.rays) (read : Hands) (u : RS)
    (forward : read (f.order (h == .R)) = some u)
    (other : read (f.order (!(h == .R))) = some u.swap) :
    Site.labels? read cs (.dependent rs) =
      some (some (.pseudoasymmetric (pseudoRSOfRS u),.pseudoasymmetric (pseudoRSOfRS u))) := by
  have cmpLR := cmp_pair f.equalRank f.different left right
  have cmpRL := cmp_pair f.equalRank.symm f.different.symm right left
  have orders (rev : Bool) :
      rayOrder? cs rev rs = some (some (f.order ((h == .R) != rev))) := by
    rw [perm_order cs rev perm]
    cases h <;> cases rev <;> first
      | apply fork_order f cs _ .gt
      | apply fork_order f cs _ .lt
    all_goals first | rw [cmpLR]; rfl' | rw [cmpRL]; rfl'
  cases h <;> cases u <;> simp_all [Site.labels?,RS.swap]

/-- Balanced compiled donor cores with independent atom identifiers, ray
permutations and constitutional rank placements at every fork. -/
inductive Binary : Nat → Type where
  | tip (order : List Nat) : Binary 0
  | fork {n : Nat} (frame : Frame) (left right : Binary n) : Binary (n+1)

abbrev EdgeRanks := Nat → Nat × Nat

def Binary.tree (ranks : EdgeRanks) : {n : Nat} → Binary n → Tree
  | _,.tip o => .node (.fixed o) .nil
  | _,@Binary.fork n f a b =>
    f.enclose (ranks n).1 (ranks n).2 (a.tree ranks) (b.tree ranks) .nil

/-- Only terminal reads appear in this condition. No descriptor or priority
outcome at an internal fork is supplied. -/
def Binary.Uniform (read : Hands) (h : RS) : {n : Nat} → Binary n → Prop
  | _,.tip o => read o = some h
  | _,.fork _ a b => a.Uniform read h ∧ b.Uniform read h

private def uniformProfile (ranks : EdgeRanks) (h : RS) : Nat → Nat → Nat → ArmProfile
  | 0,sh,de => leafProfile sh de h
  | n+1,sh,de =>
    let p := uniformProfile ranks h n (ranks n).1 (ranks n).2
    packProfile sh de [p,p] none

private theorem emptyTail (r : Hands) (k : Nat) : tailProfiles r k .nil = some [] := rfl

/-- Uniform terminal hands force complete equality of the two child profiles
at every fork, even across different atom numbers and placements of the twins. -/
theorem uniform_profile (ranks : EdgeRanks) {r h n} (t : Binary n)
    (allSame : t.Uniform r h) (sh de : Nat) :
    RingAlkeneDonors.profile? r (n+1) sh de (t.tree ranks) = some (uniformProfile ranks h n sh de) := by
  induction t generalizing sh de with
  | tip o =>
    change r o = some h at allSame
    simp [Binary.tree,RingAlkeneDonors.profile?,Forest.entries,Site.labels?,allSame]
    rfl
  | @fork n f a b ia ib =>
    let p := uniformProfile ranks h n (ranks n).1 (ranks n).2
    obtain ⟨ha,hb⟩ := allSame
    have eval := enclose_profile f sh de _ _ _ _ _ _ _ p p [] (ia ha _ _) (ib hb _ _) (emptyTail r _)
    obtain ⟨la,lb⟩ := f.supplies p p []
    have eq : RingDonorTraversal.Same p p := ⟨rfl,.refl _,rfl,rfl,rfl,rfl,rfl⟩
    rw [unassigned la lb eq f.perm] at eval
    exact eval

/-- The selected terminal has the opposite hand. All untouched terminals
keep their original hand. At the first fork the transposed carrier readings
are opposite, and each enclosing resolved order has a geometric reading. -/
def Binary.OneInverted (read : Hands) (h : RS) : {n : Nat} → Binary n → Prop
  | _,.tip o => read o = some h.swap
  | _,@Binary.fork n f a b =>
    a.OneInverted read h ∧ b.Uniform read h ∧
      if n = 0 then ∃ u, read (f.fork.order (h.swap == .R)) = some u ∧
        read (f.fork.order (!(h.swap == .R))) = some u.swap
      else ∃ u, read (f.fork.order true) = some u

/-- Every depth is evaluated by the same production recursion. The first
fork has class one, and each further enclosing fork has class two. -/
theorem binary_inversion (ranks : EdgeRanks) {r h n} (t : Binary n)
    (inversion : t.OneInverted r h) (sh de : Nat) :
    ∃ p, RingAlkeneDonors.profile? r (n+1) sh de (t.tree ranks) = some p ∧
      p.unit.value = (if n = 1 then 1 else 2) := by
  induction t generalizing sh de with
  | tip o =>
    change r o = some h.swap at inversion
    refine ⟨leafProfile sh de h.swap,?_,rfl⟩
    simp [Binary.tree,RingAlkeneDonors.profile?,Forest.entries,Site.labels?,inversion]
    rfl
  | @fork n f a b ia _ =>
    obtain ⟨inv,uniform,geom⟩ := inversion
    let s := (ranks n).1
    let d := (ranks n).2
    let quiet := uniformProfile ranks h n s d
    have hy : RingAlkeneDonors.profile? r (n+1) s d (b.tree ranks) = some quiet :=
      uniform_profile ranks b uniform s d
    cases n with
    | zero =>
      cases a with
      | tip o =>
        change r o = some h.swap at inv
        simp only [if_true] at geom
        obtain ⟨u,hand,swapped⟩ := geom
        have hx : RingAlkeneDonors.profile? r 1 s d ((Binary.tip o).tree ranks) = some (leafProfile s d h.swap) := by
          simp [Binary.tree,RingAlkeneDonors.profile?,Forest.entries,Site.labels?,inv]
          rfl
        have ev := enclose_profile f sh de _ _ _ _ _ _ _ _ _ [] hx hy (emptyTail r _)
        obtain ⟨left,right⟩ := f.supplies (leafProfile s d h.swap) quiet []
        have right' : Supplied (leafProfile s d h.swap :: quiet :: []) f.fork.right
            (leafProfile s d h.swap.swap) := by rw [show h.swap.swap = h by cases h <;> rfl]; exact right
        rw [opposite_labels left right' f.perm r u hand swapped] at ev
        refine ⟨_,ev,?_⟩
        cases u <;> rfl
    | succ n =>
      obtain ⟨active,hx,cls⟩ := ia inv s d
      simp only [Nat.succ_ne_zero,if_false] at geom
      obtain ⟨u,hand⟩ := geom
      have ev := enclose_profile f sh de _ _ _ _ _ _ _ _ _ [] hx hy (emptyTail r _)
      obtain ⟨left,right⟩ := f.supplies active quiet []
      have gt : quiet.unit.value < active.unit.value := by
        have q : quiet.unit.value = 0 := rfl
        rw [q,cls]
        split <;> decide
      rw [assigned left right gt f.perm,hand] at ev
      exact ⟨_,ev,rfl⟩

/-- Read the descriptor pair at a binary fork using the complete production
profiles of both compiled children. -/
def forkLabels? {n : Nat} (f : Frame) (a b : Binary n) (ranks : EdgeRanks) (read : Hands) :
    Option (Option RingNestedActivePair.Labels) := do
  let arm (t : Binary n) := RingAlkeneDonors.profile? read (n+1) (ranks n).1 (ranks n).2 (t.tree ranks)
  let x ← arm a
  let y ← arm b
  Site.labels? read [x,y] (.dependent f.list)

theorem fork_labels_exact {n : Nat} (f : Frame) (a b : Binary n) (ranks : EdgeRanks) (read : Hands) (h : RS)
    (inv : a.OneInverted read h) (uniform : b.Uniform read h) (u : RS)
    (hand : read (f.fork.order (if n = 0 then h.swap == .R else true)) = some u)
    (transposed : n = 0 → read (f.fork.order (!(h.swap == .R))) = some u.swap) :
    forkLabels? f a b ranks read = some (some (if n = 0 then
      (.pseudoasymmetric (pseudoRSOfRS u),.pseudoasymmetric (pseudoRSOfRS u))
      else (.chiral u,.chiral u.swap))) := by
  have hy := uniform_profile ranks b uniform (ranks n).1 (ranks n).2
  cases n with
  | zero =>
    cases a with
    | tip o =>
      change read o = some h.swap at inv
      let s := (ranks 0).1
      let d := (ranks 0).2
      have hx : RingAlkeneDonors.profile? read 1 s d ((Binary.tip o).tree ranks) = some (leafProfile s d h.swap) := by
        simp [Binary.tree,RingAlkeneDonors.profile?,Forest.entries,Site.labels?,inv]
        rfl
      dsimp only [forkLabels?]
      rw [hx,hy]
      obtain ⟨left,right⟩ := f.supplies (leafProfile s d h.swap) (leafProfile s d h.swap.swap) []
      have labs := opposite_labels left right f.perm read u hand (transposed rfl)
      cases h <;> exact labs
  | succ n =>
    obtain ⟨x,hx,cls⟩ := binary_inversion ranks a inv (ranks _).1 (ranks _).2
    dsimp only [forkLabels?]
    rw [hx,hy]
    let y := uniformProfile ranks h (n+1) (ranks (n+1)).1 (ranks (n+1)).2
    obtain ⟨left,right⟩ := f.supplies x y []
    have gt : y.unit.value < x.unit.value := by
      have quiet : y.unit.value = 0 := rfl
      rw [quiet,cls]
      split <;> decide
    change Site.labels? read [x,y] (.dependent f.list) = _
    rw [assigned left right gt f.perm]
    change read (f.fork.order true) = some u at hand
    rw [hand]
    rfl

end TetraStereo.Engine.RingDonorPropagation
assert_kernel_only TetraStereo.Engine.RingDonorPropagation.unassigned
assert_kernel_only TetraStereo.Engine.RingDonorPropagation.assigned
assert_kernel_only TetraStereo.Engine.RingDonorPropagation.propagate
assert_kernel_only TetraStereo.Engine.RingDonorPropagation.binary_inversion
assert_kernel_only TetraStereo.Engine.RingDonorPropagation.uniform_profile
assert_kernel_only TetraStereo.Engine.RingDonorPropagation.fork_labels_exact
