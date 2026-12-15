import TetraStereo.Combinatorics.UniversalContactParityStep

/-!
# A linear scan per contact for the abstract parity test

The two permission flags on an edge are indexed by endpoint equality.
A missing equality flag forces opposite bits and a missing inequality
flag forces equal bits. Missing both flags rejects the entire instance.

The index lists, fixed-address endpoints and equality-comparable vertex
labels are inputs. Each edge visits both endpoint rows, reads each flag
once and updates all rows. The eager arithmetic RAM cost charges even
an ignored update on a free edge and the suffix after an inconsistency.
`parityWithM` adds the full cost of computing the flags.
`parityM` uses two indexed Boolean reads per edge.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan

open HexagonCage.Runtime

variable {J E : Type} [DecidableEq J]

namespace Parity

def scanM (i j : E → J) (allow : E → Bool → Meter Bool) : Rows J → List E → Meter Bool
  | _, [] => unitOp true
  | t, e::es =>
    (unitOp (i e)).next fun x =>
    (unitOp (j e)).next fun y =>
    (allow e true).next fun a =>
    (allow e false).next fun b =>
    (stepM t x y a b).next fun z =>
      (scanM i j allow z.2 es).localOp (z.1 && ·)

theorem scanM_steps (i j : E → J) (allow : E → Bool → Meter Bool) (t : Rows J) (es : List E) :
    (scanM i j allow t es).steps =
      1 + es.length*(10*t.length+26) +
        (es.map fun e => (allow e true).steps + (allow e false).steps).sum := by
  induction es generalizing t with
  | nil => simp [scanM,unitOp]
  | cons e es ih =>
    simp only [scanM,Meter.next,Meter.localOp,unitOp,stepM_steps,ih,stepM_length,
      List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

private theorem split_flag (f : Bool → Meter Bool) (x y : Bool) :
    (if x == y then (f true).out else (f false).out) = (f (x == y)).out := by
  cases x <;> cases y <;> rfl

theorem scanM_iff (i j : E → J) (allow : E → Bool → Meter Bool) (t : Rows J) (es : List E)
    (cov : Covers t) :
    (scanM i j allow t es).out = true ↔
    ∃ g, ∀ e ∈ es, (allow e (paint t g (i e) == paint t g (j e))).out = true := by
  induction es generalizing t with
  | nil =>
    exact ⟨fun _ => ⟨fun _ => false,by simp⟩,fun _ => rfl⟩
  | cons e es ih =>
    simp only [scanM,Meter.next,Meter.localOp,unitOp,Bool.and_eq_true,List.forall_mem_cons]
    rw [ih _ (stepM_covers cov _ _ _ _)]
    have h := stepM_iff cov (i e) (j e) (allow e true).out (allow e false).out
      (fun f => ∀ v ∈ es, (allow v (f (i v) == f (j v))).out = true)
    simpa only [split_flag] using h

end Parity

open Parity

def parityWithM (xs : List J) (es : List E) (i j : E → J) (allow : E → Bool → Meter Bool) :
    Meter Bool :=
  (start xs).next fun t => scanM i j allow t es

def parityM (xs : List J) (es : List E) (i j : E → J) (allow : E → Bool → Bool) :
    Meter Bool :=
  parityWithM xs es i j (fun e same => unitOp (allow e same))

variable (xs : List J) (es : List E) (i j : E → J)

theorem parityWithM_steps (allow : E → Bool → Meter Bool) :
    (parityWithM xs es i j allow).steps =
      2*xs.length+3 + es.length*(10*xs.length+26) +
        (es.map fun e => (allow e true).steps + (allow e false).steps).sum := by
  simp only [parityWithM,Meter.next,start_steps,scanM_steps,start_length]
  omega

theorem parityM_steps (allow : E → Bool → Bool) :
    (parityM xs es i j allow).steps =
      2*xs.length+3 + es.length*(10*xs.length+28) := by
  rw [parityM,parityWithM_steps]
  have cost : (es.map fun _ => (1:ℕ)+1).sum = es.length * 2 := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons]
      omega
  simp only [unitOp,cost]
  ring

theorem parityWithM_iff (allow : E → Bool → Meter Bool) (full : ∀ x, x ∈ xs) :
    (parityWithM xs es i j allow).out = true ↔
    ∃ b : J → Bool, ∀ e ∈ es, (allow e (b (i e) == b (j e))).out = true := by
  simp only [parityWithM,Meter.next,scanM_iff _ _ _ _ _ (start_covers full),start_paint]

theorem parityM_iff (allow : E → Bool → Bool) (full : ∀ x, x ∈ xs) :
    (parityM xs es i j allow).out = true ↔
    ∃ b : J → Bool, ∀ e ∈ es, allow e (b (i e) == b (j e)) = true :=
  parityWithM_iff xs es i j (fun e same => unitOp (allow e same)) full

/-- An odd cycle of forced opposites fails, while changing exactly one
edge to force equality restores consistency. Self-loops and impossible
edges are tested separately. -/
theorem parity_replay :
    let run := fun edges => parityM [0,1,2] edges Prod.fst Prod.snd
    let tri : List (ℕ × ℕ) := [(0,1),(1,2),(2,0)]
    (run tri (fun _ equal => !equal)).out = false ∧
    (run tri (fun e equal => if e.1 = 2 then equal else !equal)).out = true ∧
    (run [(0,0)] (fun _ equal => !equal)).out = false ∧
    (run [(0,0)] (fun _ _ => true)).out = true ∧
    (run [(0,1)] (fun _ _ => false)).out = false := by
  decide +kernel

assert_kernel_only parityWithM_steps
assert_kernel_only parityM_steps
assert_kernel_only parityWithM_iff
assert_kernel_only parityM_iff
assert_kernel_only parity_replay

end TetraStereo.Combinatorics.Universal.Flip.Fan
