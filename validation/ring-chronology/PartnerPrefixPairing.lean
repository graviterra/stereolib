import PartnerLocalPrefix

/-! A sibling matching for bounded cuts can be supplied in physical order.
No ranked sibling addresses are needed for a prefix equality proof. -/
namespace PartnerPrefixPairing
open TetraStereo.OneCenter TetraStereo.Engine RawMolecule RingRationalLigand PartnerLocalPrefix
open private source children from TetraStereo.Engine.RingAlkeneAuxiliary
open private readSide from PartnerComponentTotal
open private Paired paired_read from TetraStereo.Engine.RingRawForkExchange
open private before stack instAntisymmTableBefore instTotalTableBefore instIsTransTableBefore
  from TetraStereo.Engine.RingRationalLigand

private def label (m : RawMolecule) (t : CanonicalSourceTree) :=
  (m.canonicalRule1aLabelAuthoritative? (source t)).map canonicalLabelValue

/-- Equality of labelled neighbourhoods through h spheres, with multiplicity.
Children on the last visible sphere may have arbitrary continuations. -/
def Matched (m m' : RawMolecule) : Nat → CanonicalSourceTree → CanonicalSourceTree → Prop
  | 0,_,_ => True
  | 1,t,u => label m t = label m' u
  | h+2,t,u => label m t = label m' u ∧
      Paired (Matched m m' (h+1)) (children t) (children u)

theorem matched_reads {m m' : RawMolecule} {h t u} (agree : Matched m m' h t u) {x y}
    (left : observe? m h t = some x) (right : observe? m' h u = some y) : x = y := by
  induction h generalizing t u x y with
  | zero => cases left; cases right; rfl
  | succ h ih =>
    cases h with
    | zero =>
      change label m t = label m' u at agree
      unfold observe? at left right
      dsimp only [label] at agree
      rw [agree] at left
      exact Option.some.inj (left.symm.trans right)
    | succ h =>
      obtain ⟨head,child⟩ := agree
      rw [observe?] at left right
      obtain ⟨z,hz,lr⟩ := Option.bind_eq_some_iff.mp left
      obtain ⟨w,hw,rr⟩ := Option.bind_eq_some_iff.mp right
      have eq : z = w := Option.some.inj (hz.symm.trans (head.trans hw))
      subst w
      obtain ⟨ts,lt,le⟩ := Option.bind_eq_some_iff.mp (show ((children t).mapM (observe? m (h+1))).bind
        (fun tables => some (stack z tables)) = some x from lr)
      obtain ⟨us,ut,ue⟩ := Option.bind_eq_some_iff.mp (show ((children u).mapM (observe? m' (h+1))).bind
        (fun tables => some (stack z tables)) = some y from rr)
      cases le; cases ue
      obtain ⟨reordered,aligned,perm⟩ := paired_read (S := Eq) child _ _ (fun _ _ a _ _ r s => ih a r s) lt ut
      rw [List.forall₂_eq_eq_eq] at aligned
      subst reordered
      letI : Std.Total before := instTotalTableBefore
      letI : IsTrans Table before := instIsTransTableBefore
      letI : Std.Antisymm before := instAntisymmTableBefore
      have sorted : ts.insertionSort before = us.insertionSort before := List.Perm.eq_of_pairwise'
        (r := before) (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
        ((List.perm_insertionSort _ _).trans (perm.trans (List.perm_insertionSort _ _).symm))
      simp [stack,sorted]

/-- A local physical matching certifies equality of the exact sorted prefixes
of two successful production reads, allowing different molecules and roots. -/
theorem prefix_eq {m m' : RawMolecule} {h t u f g d e a b x y}
    (agree : Matched m m' h t u) (left : readSide m f d a t = some x)
    (right : readSide m' g e b u = some y) : (table x).take h = (table y).take h :=
  matched_reads agree (prefix_of_component left h) (prefix_of_component right h)

end PartnerPrefixPairing
assert_kernel_only PartnerPrefixPairing.prefix_eq
