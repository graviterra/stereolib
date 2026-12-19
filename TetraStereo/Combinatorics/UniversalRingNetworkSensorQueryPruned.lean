import TetraStereo.Combinatorics.UniversalRingNetworkSensorQuerySurvival

/-!
# Local pruning with a certified cover of graph automorphisms

Filter an externally generated list, which may include the identity,
duplicates or even nongraph permutations. Completeness is the only
obligation. Only geometric symmetries of the centre need explicit
breaking nearby. The observation symmetry list can be strictly larger.
-/
namespace TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
open Equiv Set HexagonStrip Universal UniversalStereo Universal.Choice.Orbit
open Recover SensorOrbit Filter Topology

variable {I : Type}

variable (atoms : List I) (bond : I → I → Prop) (extra : Formula (I × I))
    (bank : List ℚ) (r : ℚ) (pool : List (Perm I))
    [DecidableEq I] [DecidableRel bond]

def shortlist := pool.filter fun g =>
  (atoms.any fun i => decide (g i ≠ i)) &&
  (atoms.all fun i => atoms.all fun j => decide (bond (g i) (g j) ↔ bond i j))

def live (D : I × I → ℚ) := (shortlist atoms bond pool).filter fun g =>
  (geometricF atoms g).check D

def watched (D : I × I → ℚ) := (shortlist atoms bond pool).filter fun g =>
  bank.all fun t => (sensorF atoms (contact t) g).check D

variable (full : ∀ i, i ∈ atoms) (cover : ∀ g, candidate bond g → g ∈ pool)
include full cover

theorem mem_shortlist (g : Perm I) :
    g ∈ shortlist atoms bond pool ↔ candidate bond g := by
  have u := mem_moves atoms bond full g
  rw [moves,List.mem_filter,and_iff_right
    (mem_allPerms atoms g (fun i e => (e (full i)).elim))] at u
  rw [shortlist,List.mem_filter,u]
  exact and_iff_right_of_imp (cover g)

theorem mem_live (D : I × I → ℚ) (g : Perm I) :
    g ∈ live atoms bond pool D ↔
      candidate bond g ∧ Preserved (fun ij => (D ij : ℝ)) g := by
  rw [live,List.mem_filter,mem_shortlist atoms bond pool full cover,
    Formula.check_iff,geometricF_iff atoms full]

theorem mem_watched (D : I × I → ℚ) (g : Perm I) :
    g ∈ watched atoms bond bank pool D ↔
      candidate bond g ∧ seen bank (fun ij => (D ij : ℝ)) g := by
  rw [← mem_retained atoms bond bank full,retained,watched,List.mem_filter,
    List.mem_filter,mem_shortlist atoms bond pool full cover,mem_moves atoms bond full]

theorem pruned_germ [Fintype I] (D : I × I → ℚ) :
    let E : Table I := fun ij => (D ij : ℝ)
    E ∈ closure (robustWindow bond E extra (live atoms bond pool D)
        (watched atoms bond bank pool D) bank r) ↔
      E ∈ closure (survivors bond E extra bank r) := by
  let E : Table I := fun ij => (D ij : ℝ)
  dsimp only
  rw [← survivor_eq atoms bond extra bank r full D,mem_closure_iff_frequently,
    mem_closure_iff_frequently]
  simp only [robustWindow,mem_setOf_eq,safe,mem_live atoms bond pool full cover,
    mem_watched atoms bond bank pool full cover,mem_moves atoms bond full,
    mem_retained atoms bond bank full]
  constructor
  · intro h
    have nh : ∀ᶠ F in 𝓝 E, F ∈ cell E := (cell_open E).mem_nhds (center E)
    apply (h.and_eventually nh).mono
    rintro F ⟨⟨a,b,c,d,e⟩,n⟩
    refine ⟨a,b,c,fun g u v => d g ⟨u,?_⟩ v,e⟩
    apply (reflects n g).mp
    rwa [(relabel_iff g F).mpr v]
  exact fun h => h.mono fun _ w =>
    ⟨w.1,w.2.1,w.2.2.1,fun g u => w.2.2.2.1 g u.1,w.2.2.2.2⟩

/-- Test for any live nonidentity symmetry before the costly geometric
quantifier elimination. The atom enumeration need not be irredundant. -/
def prunedCheck (D : I × I → ℚ) : Bool :=
  if h : atoms = [] then false else
  let xs := live atoms bond pool D
  ((xs.any fun _ => true) && (extra.check D &&
    (Decision.feasibleF atoms [] (atoms.head h)).check D)) &&
    robustGerm atoms bond extra xs (watched atoms bond bank pool D) bank r D

theorem pruned_eq [Fintype I] (hr : 0 ≤ r) (D : I × I → ℚ) :
    prunedCheck atoms bond extra bank r pool D =
      survivalCheck atoms bond extra bank r D := by
  rw [Bool.eq_iff_iff,survivalCheck_iff atoms bond extra bank r full hr]
  unfold prunedCheck
  split
  · rename_i h
    refine ⟨by simp,?_⟩
    rintro ⟨⟨_,g,⟨n,_⟩,_⟩,_⟩
    exact (n (Equiv.ext fun i => (List.not_mem_nil (h ▸ full i)).elim)).elim
  simp only [Bool.and_eq_true, robustGerm_iff atoms bond _ _ _ _ r full hr,
    pruned_germ atoms bond extra bank r pool full cover D]
  refine and_congr ?_ Iff.rfl
  simp only [List.any_eq_true,mem_live atoms bond pool full cover,Formula.check_iff,
    Decision.feasibleF_iff atoms [] full]
  simp [feasible,Decision.family,Realizes,and_assoc,and_comm,and_left_comm]

assert_kernel_only mem_shortlist
assert_kernel_only mem_live
assert_kernel_only mem_watched
assert_kernel_only pruned_germ
assert_kernel_only pruned_eq
end TetraStereo.Combinatorics.RingBoundary.Network.SensorQuery
