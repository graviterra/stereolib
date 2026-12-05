import CyclicOximeFaceExchange
import CyclicOximeAuxiliaryRanks

namespace CyclicOximePendantParity
open TetraStereo.OneCenter RawMolecule TetraStereo.Engine RingCyclicOxime
open CyclicOximeCorrelation CyclicOximeFaceExchange

/-- Move a distinguished ligand to the head. Each preceding ligand
changes exactly one inversion; the sign is independent of its atom ID. -/
private theorem move_count (p : Nat) (pre post : List Nat) (fresh : p ∉ pre) :
    (inversionCount (pre ++ p :: post) + pre.length) % 2 =
      inversionCount (p :: (pre ++ post)) % 2 := by
  induction pre with
  | nil => simp
  | cons x xs ih =>
    have ne : x ≠ p := fun e => fresh (e ▸ List.mem_cons_self)
    have rest := ih (fun mem => fresh (List.mem_cons_of_mem _ mem))
    simp only [List.cons_append,List.length_cons,inversionCount,List.filter_append,List.length_append] at rest ⊢
    rcases lt_or_gt_of_ne ne with h|h <;>
      simp [h, Nat.not_lt_of_ge h.le,List.filter_append] at rest ⊢ <;> omega

private theorem move_erase (p : Nat) {xs : List Nat} (mem : p ∈ xs) (nd : xs.Nodup) :
    (inversionCount xs + xs.idxOf p) % 2 = inversionCount (p :: xs.erase p) % 2 := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem mem
  have fresh : p ∉ pre := fun h => (List.nodup_append.mp nd).2.2 _ h _ List.mem_cons_self rfl
  simpa [List.idxOf_append_of_notMem fresh,List.erase_append_right _ fresh] using move_count p pre post fresh

/-- Deleting one physical ligand from two rankings preserves their relative
parity exactly when its zero-based rank changes by an even amount. -/
theorem erase_relative {xs ys : List Nat} (perm : xs.Perm ys) (nd : xs.Nodup) {p} (mem : p ∈ xs) :
    (permutationIsEven xs == permutationIsEven ys) =
      ((permutationIsEven (xs.erase p) == permutationIsEven (ys.erase p)) ==
        (xs.idxOf p % 2 == ys.idxOf p % 2)) := by
  have x := move_erase p mem nd
  have y := move_erase p (perm.mem_iff.mp mem) (perm.nodup_iff.mp nd)
  have eqn := ((perm.erase p).filter (fun n => decide (n < p))).length_eq
  simp only [inversionCount] at x y
  rw [eqn] at x
  generalize (List.filter (fun n => decide (n < p)) (ys.erase p)).length = w at x y
  unfold permutationIsEven
  generalize inversionCount xs = a at *
  generalize inversionCount ys = b at *
  generalize inversionCount (xs.erase p) = c at *
  generalize inversionCount (ys.erase p) = d at *
  generalize xs.idxOf p = i at *
  generalize ys.idxOf p = j at *
  rw [Nat.add_mod a i, Nat.add_mod w c] at x
  rw [Nat.add_mod b j, Nat.add_mod w d] at y
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;> by_cases hc : c % 2 = 0 <;>
    by_cases hd : d % 2 = 0 <;> by_cases hij : i % 2 = j % 2 <;> simp [*] <;> omega

open CyclicOximeAuxiliaryRanks CyclicOximeSparseStem

private theorem ranked_erase {p a b h : Nat} (pa : a ≠ p) (pb : b ≠ p)
    (tip : Tip) (t k : Nat) :
    (ranked tip t k p a b h).erase p = [a,b,h] ∧
    (ranked tip t k p a b h).idxOf p % 2 = (if t < k then 0 else 1) := by
  unfold ranked
  split <;> (try split) <;> simp [pa,pb,List.idxOf_cons_ne _ pa,List.idxOf_cons_ne _ pb]

/-- Delete the pendant and retain only the ordered ring arms and hydrogen.
Its exact final rank above or below the adjacent arms is immaterial.
The orientation is allowed to reverse between the two rooted readings. -/
theorem oriented_pair {m i j fr p a b h t k} (tip : Tip) (aligned : Bool)
    (read : frame? m i j = some fr) (distinct : [p,a,b,h].Nodup)
    (auxA : fr.orders.firstAux = ranked tip t k p a b h)
    (auxB : fr.orders.secondAux = ranked tip t k p b a h)
    (arms : fr.orders.besideFirst.erase p = if aligned then [a,b,h] else [b,a,h])
    (outside : fr.orders.besideFirst.idxOf p % 2 = 0) :
    rawCoupling? m i j = some ⟨aligned == decide (t < k),aligned == decide (t < k)⟩ := by
  have ph := raw_physical read
  have nd := ph.first.nodup_iff.mpr ph.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,List.nodup_nil] at distinct
  have pa := Ne.symm distinct.1.1
  have pb := Ne.symm distinct.1.2.1
  have ab := distinct.2.1.1
  have swap : permutationIsEven [a,b,h] ≠ permutationIsEven [b,a,h] := by
    rcases lt_or_gt_of_ne ab with l|l <;>
      simp [permutationIsEven,inversionCount,l,Nat.not_lt_of_ge l.le] <;> omega
  have x := ranked_erase (h := h) pa pb tip t k
  have y := ranked_erase (h := h) pb pa tip t k
  have mem : p ∈ fr.orders.firstAux := by rw [auxA]; unfold ranked; split <;> (try split) <;> simp
  have two := erase_relative (ph.first.trans ph.second.symm) nd mem
  have finalParity := erase_relative (ph.first.trans ph.besideFirst.symm) nd mem
  simp only [auxA,auxB,x.1,x.2,y.1,y.2,beq_self_eq_true] at two
  rw [auxA,x.1,x.2,arms,outside] at finalParity
  apply (prediction_iff read _).mpr
  constructor
  · intro equal
    rw [auxA,auxB] at equal
    simp [equal,swap] at two
  · rw [auxA,finalParity]
    cases aligned <;> by_cases early : t < k <;> simp [early,swap]


end CyclicOximePendantParity
assert_kernel_only CyclicOximePendantParity.erase_relative
assert_kernel_only CyclicOximePendantParity.oriented_pair
