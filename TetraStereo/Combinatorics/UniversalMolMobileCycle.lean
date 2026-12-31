import TetraStereo.Combinatorics.UniversalMolMobile
import TetraStereo.OneCenter.ProductionCIPRule1aGraphRealization

/-!
# Explicit cyclic records attaining the transfer maximum

The parameter k gives k+2 atoms. We require k ≥ 1 for a simple cycle.
The first neighbor of site 0 is the closing endpoint.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Mobile
open OneCenter

def single (i j : ℕ) : RawBond := ⟨i,j,.single⟩
def chain (k : ℕ) := (List.range k).map fun i => single i (i+1)
def mid (k : ℕ) := (List.range k).map fun i => [i,i+2]
def parents (k : ℕ) := none :: (List.range k).map some

def cycle (k : ℕ) : RawMolecule :=
  { atoms := List.replicate (k+2) nh
    bonds := single 0 (k+1) :: chain (k+1)
    neighborOrder := [k+1,1] :: (mid k ++ [[k,0]])
    introductionPredecessors := parents (k+1) }

@[simp] theorem count (k : ℕ) : (cycle k).atomCount = k+2 := by
  simp [RawMolecule.atomCount,cycle]

theorem linear (k : ℕ) :
    (cycle k).atoms.length = k+2 ∧ (cycle k).bonds.length = k+2 ∧
    (cycle k).neighborOrder.length = k+2 ∧
    (cycle k).introductionPredecessors.length = k+2 ∧
    (normalizeRawMolecule (cycle k)).tautomer.moves.length = (k+2)*(k+1) := by
  refine ⟨?_,?_,?_,?_,all_nh _ (k+2) rfl⟩ <;> simp [cycle,chain,parents,mid]

theorem edges (k : ℕ) (b : RawBond) :
    b ∈ (cycle k).bonds ↔ b = single 0 (k+1) ∨ ∃ i, i ≤ k ∧ single i (i+1) = b := by
  simp [cycle,chain]

theorem stable (k : ℕ) : (cycle k).normalizeUnspecifiedBonds = cycle k := by
  suffices h : (cycle k).bonds.map (cycle k).normalizeUnspecifiedBond = (cycle k).bonds by
    simp only [RawMolecule.normalizeUnspecifiedBonds,h]
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro b hb
  rcases (edges k b).mp hb with rfl | ⟨i,_,rfl⟩ <;> rfl

theorem admissible (k : ℕ) (pos : 0 < k) : (cycle k).Admissible := by
  constructor
  · intro b hb
    rcases (edges k b).mp hb with rfl | ⟨i,hi,rfl⟩ <;>
      simp [RawMolecule.BondEndpointsOK,single]
    omega
  · have key (i : ℕ) : (single i (i+1)).edgeKey = (i,i+1) := by
      simp [RawBond.edgeKey,single]
    change ((single 0 (k+1) :: chain (k+1)).map RawBond.edgeKey).Nodup
    rw [List.map_cons,List.nodup_cons]
    constructor
    · simp only [List.mem_map,chain,List.mem_range,single,RawBond.edgeKey]
      grind
    · rw [chain,List.map_map]
      apply List.Nodup.map _ List.nodup_range
      intro i j
      simp [key]

theorem w_zero (k : ℕ) : (cycle k).writtenNeighbors 0 = [k+1,1] := rfl

theorem w_mid (k i : ℕ) (h : i < k) : (cycle k).writtenNeighbors (i+1) = [i,i+2] := by
  have m : (mid k ++ [[k,0]])[i]? = some [i,i+2] := by
    rw [List.getElem?_append_left (by simp [mid,h])]
    simp [mid,h]
  simp [RawMolecule.writtenNeighbors,cycle,m]

theorem w_last (k : ℕ) : (cycle k).writtenNeighbors (k+1) = [k,0] := by
  have m : (mid k ++ [[k,0]])[k]? = some [k,0] := by
    rw [List.getElem?_append_right (by simp [mid])]
    simp [mid]
  simp [RawMolecule.writtenNeighbors,cycle,m]

theorem relation (k i j : ℕ) :
    0 < (cycle k).bondOrder i j ↔
      (i = 0 ∧ j = k+1) ∨ (j = 0 ∧ i = k+1) ∨
      (i ≤ k ∧ j = i+1) ∨ (j ≤ k ∧ i = j+1) := by
  by_cases e : i = j
  · subst j
    simp [RawMolecule.bondOrder_self]
    omega
  rw [RawMolecule.bondOrder_pos_iff_exists_bond _ e]
  constructor
  · rintro ⟨b,h,hc⟩
    rcases (edges k b).mp h with rfl | ⟨a,ha,rfl⟩ <;>
      simp [RawBond.connects,single] at hc <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨hi,rfl⟩|⟨hj,rfl⟩)
    · exact ⟨_,(edges k _).mpr (.inl rfl),by simp [single,RawBond.connects]⟩
    · exact ⟨_,(edges k _).mpr (.inl rfl),by simp [single,RawBond.connects]⟩
    · exact ⟨_,(edges k _).mpr (.inr ⟨i,hi,rfl⟩),by simp [single,RawBond.connects]⟩
    · exact ⟨_,(edges k _).mpr (.inr ⟨j,hj,rfl⟩),by simp [single,RawBond.connects]⟩

theorem exactRows (k : ℕ) (pos : 0 < k) : (cycle k).WrittenNeighborExact := by
  apply RawMolecule.WrittenNeighborExact.of_at
  rintro ⟨i,hi⟩
  rw [count] at hi
  cases i with
  | zero =>
    simp [w_zero,count,relation]
    grind
  | succ i =>
    by_cases e : i = k
    · subst i
      simp [w_last,count,relation]
      grind
    · have h : i < k := by omega
      simp [w_mid k i h,count,relation]
      grind

assert_kernel_only linear
assert_kernel_only stable
assert_kernel_only admissible
assert_kernel_only relation
assert_kernel_only exactRows
end TetraStereo.Combinatorics.UniversalStereo.Mobile
