import TetraStereo.Combinatorics.HexagonRuntimeWalk
import TetraStereo.Combinatorics.HexagonFrameFind

/-!
# Costed automatic cover discovery

Keep the known labels as a list, including duplicates. Inspect every
candidate at each growth step and charge a full list scan for each of
the twelve source and destination membership queries. Each extension
prepends exactly six cells. The first link is tried at every legal root.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime
variable {I : Type} [DecidableEq I]

def memberM (x : I) (S : List I) := forAny S (fun i => unitOp (decide (x = i)))

@[simp] theorem memberM_out (x : I) (S : List I) :
    (memberM x S).out = decide (x ∈ S) := by
  apply Bool.eq_iff_iff.mpr
  simp [memberM,forAny,unitOp]

@[simp] theorem memberM_steps (x : I) (S : List I) :
    (memberM x S).steps = loop S.length 1 := by
  simp [memberM,forAny,unitOp]

def usefulM (S : List I) (l : Link I) :=
  (forAll l.src.sites (fun i => memberM i S)).both
    (forAll l.dst.sites (fun i => memberM i S)) (fun a b => a && !b)

theorem usefulM_out (S : List I) (l : Link I) : (usefulM S l).out = useful S l := by
  simp [usefulM,Meter.both,forAll,useful]

def queryCost (s : ℕ) := loop 6 (loop s 1) + loop 6 (loop s 1) + 1

theorem usefulM_steps (S : List I) (l : Link I) :
    (usefulM S l).steps = queryCost S.length := by
  simp [usefulM,Meter.both,forAll,queryCost,Ring.sites]

def growM (pool : List (Link I)) : ℕ → List I → Meter (List (Link I))
  | 0, _ => unitOp []
  | k+1, S =>
    (first pool (usefulM S)).next fun
    | none => unitOp []
    | some l => (growM pool k (l.dst.sites ++ S)).localOp (l :: ·)

theorem growM_out (pool : List (Link I)) (k : ℕ) (S : List I) :
    (growM pool k S).out = grow pool k S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [growM,grow]
    simp only [Meter.next,first,usefulM_out]
    split
    next h => rw [show pool.find? (useful S) = none from h]; rfl
    next l h =>
      rw [show pool.find? (useful S) = some l from h]
      simp only [Meter.localOp,ih]

def indexSize (n : ℕ) := 12+6*n
def growthCost (n L k : ℕ) := 1 + k * (loop L (queryCost (indexSize n)) + 2)

theorem growM_bound {pool : List (Link I)} {k n L : ℕ} {S : List I}
    (hp : pool.length ≤ L) (hs : S.length + 6*k ≤ indexSize n) :
    (growM pool k S).steps ≤ growthCost n L k := by
  induction k generalizing S with
  | zero => simp [growM,unitOp,growthCost]
  | succ k ih =>
    have hf : (first pool (usefulM S)).steps ≤ loop L (queryCost (indexSize n)) := by
      apply cells_le hp
      intro l _
      rw [usefulM_steps]
      unfold queryCost
      gcongr <;> omega
    have he : growthCost n L (k+1) =
        growthCost n L k + (loop L (queryCost (indexSize n))+2) := by
      unfold growthCost
      ring
    rw [growM,Meter.next,he]
    split
    · simp only [unitOp]
      have hg : 1 ≤ growthCost n L k := Nat.le_add_right _ _
      omega
    next l _ =>
      have h := ih (S := l.dst.sites ++ S) (by
        rw [List.length_append,show l.dst.sites.length = 6 by rfl]
        omega)
      simp only [Meter.localOp]
      omega

def rootM [Fintype I] (pool : List (Link I)) (l : Link I) :=
  (growM pool (Fintype.card I) (l.dst.sites ++ l.src.sites)).localOp (Plan.mk l)

def extendM : List I → List (Link I) → Meter (List I)
  | S, [] => unitOp S
  | S, l :: ls => (extendM (l.dst.sites ++ S) ls).localOp id

omit [DecidableEq I] in
theorem extendM_spec (S : List I) (ls : List (Link I)) :
    (extendM S ls).out = extend S ls ∧
    (extendM S ls).steps = ls.length+1 ∧
    (extendM S ls).out.length = S.length+6*ls.length := by
  induction ls generalizing S with
  | nil => simp [extendM,unitOp,extend]
  | cons l ls ih =>
    obtain ⟨ha,hb,hc⟩ := ih (l.dst.sites ++ S)
    rw [extendM,Meter.localOp,extend_cons]
    simp only [id,ha,hb,List.length_cons,true_and]
    rw [ha,List.length_append] at hc
    have hl : l.dst.sites.length = 6 := rfl
    omega

variable [Fintype I]

def spansM (t : Plan I) :=
  (extendM t.first.src.sites t.links).next (fun S => every I (fun i => memberM i S))

def searchM (pool : List (Link I)) :=
  (emit pool (rootM pool)).next (fun plans => first plans spansM)

theorem rootM_out (pool : List (Link I)) (l : Link I) :
    (rootM pool l).out = fromRoot pool l := by simp [rootM,fromRoot,Meter.localOp,growM_out]

theorem spansM_out (t : Plan I) : (spansM t).out = spansAll t := by
  apply Bool.eq_iff_iff.mpr
  simp only [spansM,Meter.next,every,decide_eq_true_eq,memberM_out,spansAll,(extendM_spec _ _).1]

theorem spansM_steps (t : Plan I) :
    (spansM t).steps = t.links.length+1 + loop (Fintype.card I) (loop (6+6*t.links.length) 1)+1 := by
  obtain ⟨_,hs,hl⟩ := extendM_spec t.first.src.sites t.links
  simp only [spansM,Meter.next,every,memberM_steps,hs,hl,
    Finset.sum_const,Finset.card_univ,smul_eq_mul]
  rfl

theorem searchM_out (pool : List (Link I)) : (searchM pool).out = searchPool pool := by
  simp only [searchM,Meter.next,emit,first,rootM_out,spansM_out,searchPool]

def spanCost (n : ℕ) := n+1+1 + loop n (loop (6+6*(n+1)) 1)+1

def searchCost (n L : ℕ) :=
  loop L (growthCost n L n + 1) + loop L (spanCost n) + 1

theorem searchM_bound {pool : List (Link I)} {L : ℕ} (hp : pool.length ≤ L) :
    (searchM pool).steps ≤ searchCost (Fintype.card I) L := by
  let n := Fintype.card I
  have h₁ : (emit pool (rootM pool)).steps ≤ loop L (growthCost n L n + 1) := by
    apply cells_le hp
    intro l _
    unfold rootM Meter.localOp
    apply Nat.add_le_add_right
    exact growM_bound hp (by simp [Ring.sites,indexSize,n])
  have h₂ : (first (emit pool (rootM pool)).out spansM).steps ≤ loop L (spanCost n) := by
    simp only [emit,rootM_out]
    apply cells_le (by rwa [List.length_map])
    intro t ht
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp ht
    have hl : (fromRoot pool l).links.length ≤ n+1 :=
      Nat.succ_le_succ (grow_length _ _ _)
    rw [spansM_steps]
    unfold spanCost
    gcongr
  exact Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _

variable (G : I → I → Prop) [DecidableRel G] (atoms : List I)

def findM := (poolM G atoms).next searchM

def discovery (n m : ℕ) :=
  (walkBudget m).work + searchCost n (walkBudget m).size + 1

theorem findM_out : (findM G atoms).out = findCover G atoms := by
  simp only [findM,Meter.next,searchM_out,poolM_out,findCover]

theorem findM_bound : (findM G atoms).steps ≤ discovery (Fintype.card I) atoms.length :=
  Nat.add_le_add_right (Nat.add_le_add (poolM_fits G atoms).work
    (searchM_bound (poolM_fits G atoms).size)) _

assert_kernel_only growM_out
assert_kernel_only growM_bound
assert_kernel_only searchM_out
assert_kernel_only searchM_bound
assert_kernel_only findM_out
assert_kernel_only findM_bound

end TetraStereo.Combinatorics.HexagonCage.Runtime
