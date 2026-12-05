import CyclicOximeCircuitBonds

namespace CyclicOximeCircuitPriority
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCoreCopies RingAlkeneAuxiliary
open CyclicOximeCircuitBonds CyclicOximeReturnTotal CyclicOximeReturnOrientation
open CyclicOximeOccurrenceStem CyclicOximeSparseStem
open private coreTree? incidentAt? source from TetraStereo.Engine.RingAlkeneAuxiliary
open private side? from CyclicOximeReturnOrientation

/-- The hypotheses concern raw physical bonds and atom data. The substrate
may have arbitrary additional single-bond structure away from the named
ring. The imine frame reader need not previously have assigned any ranks. -/
theorem raw_priority {m d i u us v vs o l h n} (s : Ring m d i u us v vs o l h n)
    (neutral : ∀ id a, m.atomAt? id = some a → a.charge = 0)
    (axis : ∀ b ∈ m.bonds, b.kind = .single ∨ (b.source = i ∧ b.target = n) ∨ (b.source = n ∧ b.target = i)) :
    coreRayComparison? m d ((u::us) ++ [i]) (previous u us) v [] [] = some .gt ∧
    ∃ w : ReturnPaths m d ((u::us) ++ [i]) (previous u us) v (us.length+1), ∃ x y,
      rayKey? m w.left = some x ∧ rayKey? m w.right = some y ∧
      firstAt 1 x.rule1a y.rule1a = some (us.length+3,.gt) := by
  have iso := CyclicOximeKeyTotal.isolated i n s.admitted.1.1 neutral axis
  have labels (p : CanonicalBranchNode) : (m.canonicalRule1aLabelAuthoritative? p).isSome := by
    cases hp : p.provenance <;> simp [canonicalRule1aLabelAuthoritative?,hp,
      mancudeRule1aLabelAuthoritative?,iso,containsUndirectedEdge]
  obtain ⟨w⟩ := CyclicOximeBondReturn.reconstruct (circuit s)
  have par : (RingReturnItinerary.finish (canonicalCenterRoot d) (u::us) i).parent = previous u us :=
    CyclicOximeCircuitBonds.previous_eq (RingReturnWalk.nextNode (canonicalCenterRoot d) u) us
  rw [par] at w
  obtain ⟨x,hx,_⟩ := CyclicOximeKeyTotal.key_total labels w.left
  obtain ⟨y,hy,_⟩ := CyclicOximeKeyTotal.key_total labels w.right
  have rows := RingReturnTerminal.prefixes w.livePath w.closurePath w.liveChildren w.noChildren hx hy
  have result := return_sphere rows.1 rows.2
  refine ⟨?_,w,x,y,hx,hy,result⟩
  have att {α : Type} {o : Option α} {a : α} (ok : o = some a) : o.attach = some ⟨a,ok⟩ := Option.attach_eq_some ..
  have checked : (certifyReturn? m d ((u::us) ++ [i]) (previous u us) v (us.length+1)).isSome := by
    simp only [certifyReturn?,att w.built,att w.reached,att w.first,att w.second,Option.bind_eq_bind,Option.bind_some,
      RingReturnWalk.peel_complete w.livePath,RingReturnWalk.peel_complete w.closurePath,w.liveID,w.real,
      w.closureID,w.duplicate,beq_self_eq_true,w.liveChildren,w.noChildren,decide_true,Bool.and_self,guard,if_true,
      Option.pure_def,att hx,att hy,rows.1,rows.2,and_self]
    rw [dif_pos ⟨w.distinct,trivial⟩]
    rfl
  obtain ⟨cert,_⟩ := Option.isSome_iff_exists.mp checked
  exact cert.down

end CyclicOximeCircuitPriority
assert_kernel_only CyclicOximeCircuitPriority.raw_priority
