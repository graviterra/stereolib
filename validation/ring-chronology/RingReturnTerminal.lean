import RingReturnStem

namespace RingReturnTerminal
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies
open CyclicOximeOccurrenceStem CyclicOximeSparseStem CyclicOximeTerminalInventory
open private decompose root_layer leaf from RingReturnStem
open private merged_head terminal_carbon from CyclicOximeTerminalInventory
open private extension from CyclicOximeAuxiliaryRanks
open private RingAlkeneAuxiliary.children from TetraStereo.Engine.RingAlkeneAuxiliary
open private le_foldl_max from TetraStereo.OneCenter.LocalizedCumulativeChildShapeRecovery

private abbrev higher (a b : CanonicalBranchKey) := compareCanonicalBranchKeys a b ≠ .lt

private theorem insertion {key ks result} (hit : insertCanonicalKey? key ks = some result) :
    result = List.orderedInsert higher key ks := by
  induction ks generalizing result with
  | nil => cases hit; rfl
  | cons x xs ih =>
    cases h : compareCanonicalBranchKeys? key x with
    | none => simp [insertCanonicalKey?,h] at hit
    | some o =>
      have cmp := compareCanonicalBranchKeys_eq_of_eq_some _ _ _ h
      cases o <;> simp [insertCanonicalKey?,h] at hit <;> simp [List.orderedInsert,higher,cmp]
      · obtain ⟨r,hr,rfl⟩ := hit
        exact congrArg (x :: ·) (ih hr)
      all_goals exact hit.symm

private theorem descending {ks sorted} (hit : sortCanonicalKeys? ks = some sorted) : sorted.Pairwise higher := by
  letI := TetraStereo.Examples.CanonicalBranchNaturality.compareCanonicalBranchKeys_transCmp
  letI : Std.Total higher := ⟨fun a b => by
    by_cases ab : compareCanonicalBranchKeys a b = .lt
    · exact Or.inr (by simp [higher,Std.OrientedCmp.gt_of_lt ab])
    · exact Or.inl ab⟩
  letI : IsTrans _ higher := ⟨fun _ _ _ => Std.TransCmp.ge_trans⟩
  induction ks generalizing sorted with
  | nil => cases hit; exact .nil
  | cons x xs ih =>
    obtain ⟨r,hr,hs⟩ := Option.bind_eq_some_iff.mp hit
    rw [insertion hs]
    exact (ih hr).orderedInsert x r

private def keyZ (v : CanonicalBranchKey) := ((v.rule1a.head?.getD []).head?.map (fun e => e.2.numerator)).getD 0

private theorem first_lt {x y : CanonicalBranchKey} {a b : Nat} {xs ys : Layers}
    (hx : x.rule1a = atom a :: xs) (hy : y.rule1a = atom b :: ys) (lt : a < b) :
    compareCanonicalBranchKeys x y = .lt := by
  have layer : compareSparseCanonicalLayer compareCIPAtomicLabel (atom a) (atom b) = .lt := by
    simp [atom,compareSparseCanonicalLayer,List.compareLex_cons_cons,compareSparseCanonicalEntry_samePath,
      compareCIPAtomicLabel,CIPAtomicLabel.effectiveDenominator,Nat.compare_eq_lt.mpr lt]
  simp [compareCanonicalBranchKeys,Ordering.byKey,compareLex,compareSparseCanonicalLayers,
    hx,hy,List.compareLex_cons_cons,layer]

/-- The immediate child charges determine the first row of the terminal
on every successful constitutional read, at any degree. -/
theorem tip_rows {m t k zs} (read : rayKey? m t = some k) (z : labeled m t 6)
    (inv : Inventory m t zs) (ne : zs ≠ []) :
    ∃ rest, k.rule1a = atom 6 :: row zs :: rest := by
  obtain ⟨root,ks,ss,hr,hk,hs,rfl⟩ := decompose read
  obtain ⟨tags,perm,desc⟩ := inv
  have hdr {u v} (hu : u ∈ RingAlkeneAuxiliary.children t) (ok : rayKey? m u = some v) :
      ∃ rest, v.rule1a = atom (charge m u) :: rest := by
    obtain ⟨r,_,sorted,rr,_,_,rfl⟩ := decompose ok
    change ∃ _, r.rule1a ++ mergeCanonicalAtomicChildren sorted = _
    rw [root_layer (tags u hu) rr]
    exact ⟨_,rfl⟩
  have zEq {u v} (hu : u ∈ RingAlkeneAuxiliary.children t) (ok : rayKey? m u = some v) : keyZ v = charge m u := by
    obtain ⟨_,q⟩ := hdr hu ok
    simp [keyZ,q,atom]
  have sp := sortCanonicalKeys?_perm _ _ hs
  have heads (v) (hv : v ∈ ss) : ∃ rest, v.rule1a = atom (keyZ v) :: rest := by
    obtain ⟨u,hu,ok⟩ := RingRetainedUnitPass.forOutput hk (sp.mem_iff.mp hv)
    rw [zEq hu ok]
    exact hdr hu ok
  have numbers : ks.map keyZ = (RingAlkeneAuxiliary.children t).map (charge m) := by
    have rel := CertifiedLocalizedCIPInput.TerminalTie.mapM_forall₂ _ _ _ hk
    have lift {cs vs} (r : List.Forall₂ (fun c v => rayKey? m c = some v) cs vs)
        (sub : cs ⊆ RingAlkeneAuxiliary.children t) : vs.map keyZ = cs.map (charge m) := by
      induction r with
      | nil => rfl
      | cons ok _ ih => exact congrArg₂ List.cons (zEq (sub (.head _)) ok) (ih fun _ h => sub (.tail _ h))
    exact lift rel (fun _ h => h)
  have ranked : (ss.map keyZ).Pairwise (· ≥ ·) := by
    apply List.pairwise_map.mpr
    apply (descending hs).imp_of_mem
    intro a b ha hb ab
    obtain ⟨_,x⟩ := heads a ha
    obtain ⟨_,y⟩ := heads b hb
    exact Nat.le_of_not_gt fun bad => ab (first_lt x y bad)
  have nums : ss.map keyZ = zs := List.Perm.eq_of_pairwise (le := (· ≥ ·))
    (fun _ _ _ _ a b => Nat.le_antisymm b a) ranked desc ((sp.map keyZ).trans (numbers ▸ perm))
  obtain ⟨tail,h⟩ := merged_head (ks := ss) (zs := keyZ) (fun e => ne (by simpa [e] using nums.symm)) heads
  change ∃ _, root.rule1a ++ mergeCanonicalAtomicChildren ss = _
  rw [root_layer z hr,h,nums]
  exact ⟨tail,rfl⟩

private theorem take_stem (k : Nat) (r : Layer) (rs : Layers) :
    (stem k (r::rs)).take (k+1) = stem k [r] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [stem,← List.map_take,ih]

/-- The two key guards of the oxime return checker follow from the
occurrence paths and terminal atom inventories at every ring size. -/
theorem prefixes {m k l r u v x y} (left : Path m k l u) (right : Path m k r v)
    (live : Inventory m u [6,6,1]) (closure : Inventory m v [])
    (lx : rayKey? m l = some x) (ry : rayKey? m r = some y) :
    x.rule1a.take (k+2) = atom 6 :: stem k [row [6,6,1]] ∧ y.rule1a = atom 6 :: stem k [] := by
  obtain ⟨tx,rs,hx,ex,rx⟩ := RingReturnStem.compiled left lx
  obtain ⟨ty,ds,hy,ey,dy⟩ := RingReturnStem.compiled right ry
  obtain ⟨later,liveRows⟩ := tip_rows hx (terminal_carbon left) live (by decide)
  have empty : RingAlkeneAuxiliary.children v = [] := by simpa using List.Perm.nil_eq closure.2.1.symm
  have deadRows := leaf (terminal_carbon right) empty hy
  rw [ex] at liveRows
  rw [ey] at deadRows
  cases liveRows
  cases deadRows
  exact ⟨by rw [rx]; exact congrArg (atom 6 :: ·) (take_stem ..),dy⟩

end RingReturnTerminal
assert_kernel_only RingReturnTerminal.tip_rows
assert_kernel_only RingReturnTerminal.prefixes
