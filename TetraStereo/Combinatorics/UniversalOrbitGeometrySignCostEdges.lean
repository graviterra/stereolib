import TetraStereo.Combinatorics.UniversalOrbitGeometrySignFast
import TetraStereo.Combinatorics.UniversalOrbitGeometrySignCostDecode
import TetraStereo.Combinatorics.UniversalOrbitPermCountSign

/-!
# Sharing the charts and charging all signed comparisons

Build a block and its two renamed copies once for each component.
Store those three references together in an indexed array. Each pair
then shares its two endpoint constraints across both polarities.
A surcharge per full decision exposes the number of these calls.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Arithmetic
open HexagonCage.Runtime Work

variable {α : Type} {n : ℕ}

structure Packet (α : Type) where
  base : Formula α
  left : Formula (α ⊕ α)
  right : Formula (α ⊕ α)

def pack (q : Formula α) : Packet α := ⟨q,q.rename Sum.inl,q.rename Sum.inr⟩

def storeM (n : ℕ) (ps : List (Packet α)) : Meter (Fin n → Packet α) :=
  let a := ps.toArray
  ⟨fun i => a[i.val]?.getD ⟨.bot,.bot,.bot⟩,loop ps.length 1⟩

def scheduleM (n : ℕ) :=
  (⟨List.finRange n,loop n 1⟩ : Meter (List (Fin n))).next fun is =>
    concatMap is fun i => emit is fun j => unitOp (i,j)

def scheduleCost (n : ℕ) := loop n 1 + loop n (loop n 1 + n) + 1

theorem scheduleM_out (n : ℕ) : (scheduleM n).out = schedule n := rfl

theorem scheduleM_steps (n : ℕ) : (scheduleM n).steps = scheduleCost n := by
  simp only [scheduleM,Meter.next,concatMap,emit,unitOp,List.length_map,List.length_finRange,
    cells_const,scheduleCost]

variable [DecidableEq α] (xs : List α) (g : Formula α)

def packetM (r : Record α) :=
  (blockM xs g r).next fun q => (renameFM Sum.inl q).both (renameFM Sum.inr q) (Packet.mk q)

def packetCost (r : Record α) :=
  let k := formulaNodes (block xs g r)
  blockCost xs g r + (k+k+1) + 1

theorem packetM_out (r : Record α) : (packetM xs g r).out = pack (block xs g r) := by
  simp only [packetM,Meter.next,Meter.both,blockM_out,renameFM_out,pack]

theorem packetM_steps (r : Record α) : (packetM xs g r).steps = packetCost xs g r := by
  simp only [packetM,Meter.next,Meter.both,blockM_out,blockM_steps,renameFM_steps,packetCost]

def storeBlocksM (rs : List (Record α)) := (emit rs (packetM xs g)).next (storeM rs.length)

def storeBlocksCost (rs : List (Record α)) := cells rs (packetCost xs g) + loop rs.length 1 + 1

theorem storeBlocksM_out :
    (storeBlocksM xs g (census xs g)).out = fun i => pack (panel xs g i) := by
  funext i
  simp [storeBlocksM,Meter.next,emit,storeM,packetM_out,panel_apply]

theorem storeBlocksM_steps (rs : List (Record α)) :
    (storeBlocksM xs g rs).steps = storeBlocksCost xs g rs := by
  simp only [storeBlocksM,Meter.next,emit,storeM,List.length_map,packetM_steps,storeBlocksCost]

variable (d r : Formula (α ⊕ α))

def checkM (fee : ℕ) (ys : List (α ⊕ α)) (q : Formula (α ⊕ α)) : Meter Bool :=
  let call := decideSatM ys q
  ⟨call.out,call.steps+fee⟩

def edgeM (fee : ℕ) (ys : List (α ⊕ α)) (p : Fin n → Packet α) (ij : Fin n × Fin n) :=
  (unitOp ((p ij.1).left.and (p ij.2).right)).next fun pair =>
    (checkM fee ys (pair.and d)).both (checkM fee ys (pair.and r))
      (fun a b => row ij.1 ij.2 (a,b))

def edgeCost (P : Panel α n) (ij : Fin n × Fin n) :=
  let a := P ij.1
  let b := P ij.2
  work (copies xs) (edgeF a b d) + work (copies xs) (edgeF a b r) + 3

variable (P : Panel α n) (fee : ℕ)

theorem edgeM_out (ij : Fin n × Fin n) :
    (edgeM d r fee (copies xs) (fun i => pack (P i)) ij).out =
      row ij.1 ij.2 (edges xs P d r ij.1 ij.2) := by
  simp only [edgeM,checkM,unitOp,Meter.next,Meter.both,pack,decideSatM_out,edges,hit,edgeF]

theorem edgeM_steps (ij : Fin n × Fin n) :
    (edgeM d r fee (copies xs) (fun i => pack (P i)) ij).steps =
      edgeCost xs d r P ij + 2*fee := by
  simp only [edgeM,checkM,unitOp,Meter.next,Meter.both,pack,decideSatM_steps,edgeCost,edgeF]
  omega

def rowsM (ys : List (α ⊕ α)) (p : Fin n → Packet α) :=
  (scheduleM n).next fun is => emit is (edgeM d r fee ys p)

def rowsCost := scheduleCost n + cells (schedule n) (edgeCost xs d r P) + 1

theorem rowsM_out :
    (rowsM d r fee (copies xs) (fun i => pack (P i))).out = rows (edges xs P d r) := by
  simp only [rowsM,Meter.next,scheduleM_out,emit,edgeM_out,rows]

theorem cells_extra {A : Type} (f : A → ℕ) (k : ℕ) (l : List A) :
    cells l (fun x => f x + k) = cells l f + l.length*k := by
  induction l with
  | nil => simp [cells]
  | cons a l ih =>
    simp only [cells,List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul] at *
    omega

theorem rowsM_steps :
    (rowsM d r fee (copies xs) (fun i => pack (P i))).steps = rowsCost xs d r P + 2*n^2*fee := by
  have h : (schedule n).length = n^2 :=
    (List.length_product (List.finRange n) (List.finRange n)).trans
      (by rw [List.length_finRange,sq])
  simp only [rowsM,Meter.next,scheduleM_out,scheduleM_steps,emit,edgeM_steps,cells_extra,h,rowsCost]
  ring

assert_kernel_only scheduleM_out
assert_kernel_only scheduleM_steps
assert_kernel_only packetM_out
assert_kernel_only packetM_steps
assert_kernel_only storeBlocksM_out
assert_kernel_only storeBlocksM_steps
assert_kernel_only edgeM_out
assert_kernel_only edgeM_steps
assert_kernel_only rowsM_out
assert_kernel_only cells_extra
assert_kernel_only rowsM_steps
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Mirror.Graph.Arithmetic
