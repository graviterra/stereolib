import TetraStereo.Combinatorics.UniversalPlaneBinary
import TetraStereo.Combinatorics.UniversalPlaneDichotomy
import TetraStereo.Combinatorics.UniversalPlaneGraph
import TetraStereo.Combinatorics.UniversalPlaneSearch
import TetraStereo.Combinatorics.UniversalContactSafeInput

/-!
# A sharp change of decision problem with the leg interval

The input supplies the signed incidence list. On one part of parameter
space each hub implements a not-all-equal clause. Elsewhere two edges
per clause suffice. The solver decides the original injective spatial
problem. The list of clauses is accessed by index, without inferring
the construction from an unannotated distance graph.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonCage.Runtime Universal.Flip.Fan
variable {n m : ℕ} (C : Fin m → Clause n)

def literalM (w : Word (Fin n)) (a : Literal n) :=
  (bitM w a.1).localOp fun x => if a.2 then !x else x

def clauseM (w : Word (Fin n)) (a : Clause n) :=
  (literalM w a.1).next fun x =>
  (literalM w a.2.1).next fun y =>
  (literalM w a.2.2).localOp fun z => decide (¬ (x=y ∧ y=z))

def checkM (js : List (Fin m)) (w : Word (Fin n)) :=
  forAll js fun j => clauseM w (C j)

def searchM :=
  (tipIndicesM n).next fun xs =>
  (tipIndicesM m).next fun js =>
    branchM (checkM C js) xs []

theorem checkM_iff (w : Word (Fin n)) :
    (checkM C (List.finRange m) w).out = true ↔ ∀ j, Accepts (Plane.bits w) (C j) := by
  simp only [checkM,forAll,List.all_eq_true,List.mem_finRange,forall_const,clauseM,
    literalM,Meter.next,Meter.localOp,decide_eq_true_eq,Accepts,eval,Plane.bits]

theorem searchM_iff : (searchM C).out = true ↔ ∃ s, ∀ j, Accepts s (C j) := by
  simp only [searchM,Meter.next,tipIndicesM_out,branchM_spec,List.append_nil,checkM_iff]
  constructor
  · rintro ⟨w,_,ok⟩
    exact ⟨_,ok⟩
  rintro ⟨s,ok⟩
  let w := (List.finRange n).reverse.map fun i => (i,s i)
  have eq : Plane.bits w = s := funext fun i => cached _ s i
    (List.mem_reverse.mpr (List.mem_finRange i))
  exact ⟨w,by simp [w,List.map_map,Function.comp_def],eq.symm ▸ ok⟩

theorem checkM_steps (w : Word (Fin n)) :
    (checkM C (List.finRange m) w).steps = loop m (6*w.length+12) := by
  have one (j) : (clauseM w (C j)).steps = 6*w.length+12 := by
    simp only [clauseM,literalM,Meter.next,Meter.localOp,bitM_steps]
    omega
  simp only [checkM,forAll,one,cells_const,List.length_finRange]

def searchCost (n m : ℕ) := n+m+4 + 2^n * (loop m (6*n+12) + 5)

theorem searchM_steps : (searchM C).steps ≤ searchCost n m := by
  have b := branchM_steps (checkM C (List.finRange m)) (List.finRange n) []
    (loop m (6*n+12)) (by
      intro w e
      rw [checkM_steps,e,List.length_finRange,List.length_nil,Nat.add_zero]; exact le_rfl)
  rw [List.length_finRange] at b
  simp only [searchM,Meter.next,tipIndicesM_out,tipIndicesM_steps,searchCost]
  omega

variable (l h : ℚ)

private def orderedM := (unitOp (hardQ l h)).next fun hard =>
  if hard then searchM C else binaryM C l h

private theorem orderedM_iff (ord : l ≤ h) :
    (orderedM C l h).out = true ↔ System C l h := by
  have le : (l:ℝ) ≤ h := by exact_mod_cast ord
  simp only [orderedM,Meter.next,unitOp]
  split
  next e => exact (searchM_iff C).trans (system_hard C l h le ((hardQ_iff l h).mp e)).symm
  next e =>
    exact (binaryM_iff C l h (mt (hardQ_iff l h).mpr e)).trans
      (system_allowed C l h le).symm

private theorem orderedM_steps : (orderedM C l h).steps ≤
    (if hardQ l h then searchCost n m else binaryCost n m) + 2 := by
  simp only [orderedM,Meter.next,unitOp]
  split
  · have b := searchM_steps C
    omega
  rw [binaryM_steps]
  omega

private theorem orderedM_binary (easy : ¬ Hard l h) :
    (orderedM C l h).steps = binaryCost n m + 2 := by
  have a := mt (hardQ_iff l h).mp easy
  simp only [orderedM,Meter.next,unitOp,if_neg a,binaryM_steps]
  omega

/-- No hub edge reads its interval on the empty clause list. -/
theorem reversed_iff (bad : h < l) : System C l h ↔ m = 0 := by
  constructor
  · rintro ⟨_,_,_,_,_,legs⟩
    by_contra ne
    have v := legs ⟨0,Nat.pos_of_ne_zero ne⟩ 0
    exact (not_le_of_gt (show (h:ℝ) < l by exact_mod_cast bad)) (v.1.trans v.2)
  intro e
  subst m
  obtain ⟨p,q,d,r,w,_⟩ := encode_system C (41/16) (41/16) ⟨le_rfl,le_rfl⟩
    (fun _ => false) (fun j => Fin.elim0 j)
  exact ⟨p,q,d,r,w,fun j => Fin.elim0 j⟩

def bandM := (unitOp (decide (l ≤ h))).next fun ordered =>
  if ordered then orderedM C l h else unitOp (decide (m = 0))

theorem bandM_iff : (bandM C l h).out = true ↔ System C l h := by
  by_cases ord : l ≤ h
  · simpa only [bandM,Meter.next,unitOp,decide_eq_true ord,if_true] using
      orderedM_iff C l h ord
  simp [bandM,Meter.next,unitOp,ord,reversed_iff C l h (lt_of_not_ge ord)]

theorem bandM_steps : (bandM C l h).steps ≤
    (if hardQ l h then searchCost n m else binaryCost n m) + 4 := by
  simp only [bandM,Meter.next,unitOp]
  split
  · have b := orderedM_steps C l h
    omega
  dsimp only
  omega

theorem bandM_binary (ord : l ≤ h) (easy : ¬ Hard l h) :
    (bandM C l h).steps = binaryCost n m + 4 := by
  simp only [bandM,Meter.next,unitOp,decide_eq_true ord,if_true,orderedM_binary C l h easy]
  omega

theorem hard3 (ord : l ≤ h) (regime : Hard l h) :
    Three.Sat C ↔ System (fun j => (Three.expand C).get j) l h := by
  rw [reduction3,instance3,embedded_iff,system_hard _ _ _ (by exact_mod_cast ord) regime]

assert_kernel_only searchM_iff
assert_kernel_only searchM_steps
assert_kernel_only reversed_iff
assert_kernel_only bandM_iff
assert_kernel_only bandM_steps
assert_kernel_only bandM_binary
assert_kernel_only hard3
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
