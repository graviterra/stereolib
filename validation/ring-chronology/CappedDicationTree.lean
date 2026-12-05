import CappedDicationGraph
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Physical acyclicity of the methyl-capped controls, including explicit hydrogens. -/
namespace CappedDicationTree
open TetraStereo.OneCenter RawMolecule PartnerRingTopology RawRingClosure
open CappedBondInventory CappedDicationGraph PartnerDepth.Molecules
open private single keep size_core from CappedBondInventory
open private old_admit from CappedDicationGraph

/-- A methyl cap on each end of a written single bond preserves graph admission. -/
theorem core_admitted {m : RawMolecule} {a b} (ad : m.Admissible) (cut : single a b ∈ m.bonds) :
    (core m a b).Admissible := by
  have ends := ad.1 _ cut
  change a < m.atomCount ∧ b < m.atomCount ∧ a ≠ b at ends
  constructor
  · intro e he
    change e ∈ m.bonds.filter _ ++ [single a m.atomCount,single b (m.atomCount+1)] at he
    rw [BondEndpointsOK,size_core]
    rcases List.mem_append.mp he with old|fresh
    · obtain ⟨l,r,apart⟩ := ad.1 e (List.mem_filter.mp old).1
      exact ⟨by omega,by omega,apart⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at fresh
      rcases fresh with rfl|rfl <;> dsimp <;> omega
  · have valid := ((List.filter_sublist (p := keep a b) (l := m.bonds)).map RawBond.edgeKey).nodup ad.2
    have bounds {key} (h : key ∈ (m.bonds.filter (keep a b)).map RawBond.edgeKey) : key.2 < m.atomCount := by
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
      obtain ⟨l,r,_⟩ := ad.1 e (List.mem_filter.mp he).1
      simpa [RawBond.edgeKey] using And.intro l r
    simp only [BondRecordsUnique,core,List.map_append,List.nodup_append]
    refine ⟨valid,?_,?_⟩
    · simp [RawBond.edgeKey,Nat.max_eq_right ends.1.le,Nat.max_eq_right (show b ≤ m.atomCount+1 by omega)]
    · intro key h other bad same
      subst other
      have bound := bounds h
      simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at bad
      rcases bad with rfl|rfl <;> simp [RawBond.edgeKey] at bound

theorem opened_admitted (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    (opened n high right j).Admissible :=
  PartnerRootTotal.expansion_admissible _ (core_admitted (old_admit n high) (cut_present n high right j))

/-- Vertices are written atom indices. Each physical bond is one undirected edge. -/
def atomGraph (m : RawMolecule) : SimpleGraph (Fin m.atomCount) where
  Adj x y := x ≠ y ∧ Linked m x.val y.val
  symm _ _ h := ⟨Ne.symm h.1,linked_comm h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem connected_graph {m : RawMolecule} (well : m.WellFormed) (pos : 0 < m.atomCount)
    (visits : ∀ i < m.atomCount, Reach m i) : (atomGraph m).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨0,pos⟩,fun v => ?_⟩
  have path {i} (w : Reach m i) : ∀ h : i < m.atomCount, (atomGraph m).Reachable ⟨0,pos⟩ ⟨i,h⟩ := by
    induction w with
    | refl => intro _; exact .rfl
    | @tail u v _ step ih =>
      intro hv
      obtain ⟨e,mem,joins⟩ := step
      have ⟨l,r,apart⟩ := well e mem
      have dirs := joins
      simp [RawBond.connects] at dirs
      have hu : u < m.atomCount := by grind
      have diff : (⟨u,hu⟩ : Fin m.atomCount) ≠ ⟨v,hv⟩ := by
        intro eq
        have := congrArg Fin.val eq
        grind
      exact (ih hu).trans (SimpleGraph.Adj.reachable (G := atomGraph m) ⟨diff,e,mem,joins⟩)
  exact path (visits v v.isLt) v.isLt

private theorem edge_bound (m : RawMolecule) (well : m.WellFormed) :
    Nat.card (atomGraph m).edgeSet ≤ m.bonds.length := by
  classical
  let pairs := m.bonds.attach.map (fun e =>
    s((⟨e.val.source,(well _ e.property).1⟩ : Fin m.atomCount),⟨e.val.target,(well _ e.property).2.1⟩))
  have subset : (atomGraph m).edgeFinset ⊆ pairs.toFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | hf x y =>
      intro h
      obtain ⟨_,b,mem,joins⟩ := ((SimpleGraph.mem_edgeFinset.mp h) :
        (atomGraph m).Adj x y)
      apply List.mem_toFinset.mpr
      apply List.mem_map.mpr
      refine ⟨⟨b,mem⟩,List.mem_attach ..,?_⟩
      simp [RawBond.connects] at joins
      simpa [Sym2.eq_iff,Fin.ext_iff] using joins
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
  exact (Finset.card_le_card subset).trans (by simpa [pairs] using List.toFinset_card_le pairs)

/-- Every allowed cut of either opposite arm produces a connected, acyclic
graph on the actual hydrogen-expanded atom and bond records. -/
theorem opened_isTree (n : Nat) (high right : Bool) (j : Fin (n+3)) :
    (atomGraph (opened n high right j)).IsTree := by
  let m := opened n high right j
  have ⟨numAtoms,numBonds⟩ := sizes n high right j
  change m.atomCount = _ at numAtoms
  change m.bonds.length = _ at numBonds
  have well := (opened_admitted n high right j).1
  have conn := connected_graph well (show 0 < m.atomCount by omega) (connected n high right j)
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨conn,?_⟩
  have lo := conn.card_vert_le_card_edgeSet_add_one
  have hi := edge_bound m well
  change Nat.card (Fin m.atomCount) ≤ Nat.card (atomGraph m).edgeSet+1 at lo
  change Nat.card (atomGraph m).edgeSet+1 = Nat.card (Fin m.atomCount)
  simp only [Nat.card_fin] at lo ⊢
  omega

end CappedDicationTree
assert_kernel_only CappedDicationTree.opened_admitted
assert_kernel_only CappedDicationTree.opened_isTree
