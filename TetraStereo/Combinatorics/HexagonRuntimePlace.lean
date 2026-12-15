import TetraStereo.Combinatorics.HexagonRuntimeWords

/-!
# Costing placement without hidden function evaluation

Tabulate every intermediate coordinate map before taking the next
step. Each entry uses a fixed number of reads from the previous
table and one fixed arithmetic calculation. Each step first fetches
its bit once, using either the explicit word or a third-arm search.
-/

namespace TetraStereo.Combinatorics.HexagonCage.Runtime
variable {I : Type} [Fintype I]

/-- Materialize a finite table, charging each entry separately. -/
def tableM (f : I → Meter P) : Meter (I → P) :=
  ⟨fun i => (f i).out,1 + ∑ i, ((f i).steps + 1)⟩

variable [DecidableEq I]

def stepsM (readBit : Ring I → Meter Bool) : List (Link I) → (I → P) → Meter (I → P)
  | [], q => unitOp q
  | l :: ls, q =>
    (readBit l.dst).next fun b =>
    (tableM fun i => unitOp (advance (fun _ => b) q l i)).next (stepsM readBit ls)

def placeM (t : Plan I) (readBit : Ring I → Meter Bool) :=
  let r := t.first.src
  (readBit r).next fun b =>
  (tableM fun i => unitOp (write (fun _ => 0) r 0 qa qb qc b i)).next (stepsM readBit t.links)

theorem stepsM_out (readBit : Ring I → Meter Bool) (ls : List (Link I)) (q : I → P) :
    (stepsM readBit ls q).out = ls.foldl (advance (fun r => (readBit r).out)) q := by
  induction ls generalizing q with
  | nil => rfl
  | cons l ls ih =>
    rw [stepsM,List.foldl_cons]
    simp only [Meter.next,tableM,unitOp,ih]
    rfl

theorem placeM_out (t : Plan I) (readBit : Ring I → Meter Bool) :
    (placeM t readBit).out = place t (fun r => (readBit r).out) := by
  simp only [placeM,Meter.next,tableM,unitOp,stepsM_out,place]

def placeCost (n r k : ℕ) := 1 + r * (k + loop n 1 + 2)

theorem stepsM_cost {readBit : Ring I → Meter Bool} {k : ℕ}
    (hk : ∀ r, (readBit r).steps = k) (ls : List (Link I)) (q : I → P) :
    (stepsM readBit ls q).steps = placeCost (Fintype.card I) ls.length k := by
  induction ls generalizing q with
  | nil => simp [stepsM,unitOp,placeCost]
  | cons l ls ih =>
    rw [stepsM]
    simp only [Meter.next,hk,ih,tableM,unitOp,Finset.sum_const,Finset.card_univ,
      smul_eq_mul,List.length_cons,placeCost,loop]
    ring

theorem placeM_cost {readBit : Ring I → Meter Bool} {k : ℕ}
    (hk : ∀ r, (readBit r).steps = k) (t : Plan I) :
    (placeM t readBit).steps = placeCost (Fintype.card I) t.rings.length k := by
  simp only [placeM,Meter.next,hk,stepsM_cost hk,tableM,unitOp,Finset.sum_const,Finset.card_univ,
    smul_eq_mul,Plan.rings,List.length_cons,List.length_map,placeCost,loop]
  ring

assert_kernel_only placeM_out
assert_kernel_only placeM_cost

end TetraStereo.Combinatorics.HexagonCage.Runtime
