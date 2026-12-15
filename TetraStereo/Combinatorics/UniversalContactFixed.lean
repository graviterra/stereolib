import TetraStereo.Combinatorics.UniversalContactData
import TetraStereo.Combinatorics.UniversalContactNestedRoots
import TetraStereo.Combinatorics.UniversalContactParityCycle

/-!
# The contact graph at one rational base length

Each edge offers two flags. If it forbids a sign product, the other
product is forced. An edge forbidding both supplies contradictory
equations. A single odd-parity closed walk is the exact obstruction.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Fan.Data
open Set HexagonCage.Runtime

variable {J E : Type} (D : Data J E)

def edgeM (u : ℚ) (e : E) (P : Bool) :=
  gateM u (D.k (D.i e)) (D.k (D.j e)) (D.lo e) (D.hi e) P

def probeM (e : E) (s : ℚ) :=
  (unitOp (4-s)).next fun u => (D.edgeM u e true).or (D.edgeM u e false)

def flags (s : ℚ) (e : E) (P : Bool) := (D.edgeM (4-s) e P).out

def fixedM [DecidableEq J] (s : ℚ) :=
  (unitOp (4-s)).next fun u => parityWithM D.xs D.es D.i D.j (D.edgeM u)

theorem probeM_steps (e : E) (s : ℚ) : (D.probeM e s).steps = 65 := rfl

theorem fixedM_steps [DecidableEq J] (s : ℚ) :
    (D.fixedM s).steps = 2*D.xs.length + 5 + D.es.length*(10*D.xs.length+88) := by
  have sum (es : List E) : (es.map (fun _ => (62:ℕ))).sum = es.length * 62 := by
    induction es with
    | nil => simp
    | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; ring
  simp only [fixedM,Meter.next,unitOp,parityWithM_steps,edgeM,gateM_steps,
    show 31+31 = (62:ℕ) by decide,sum]
  ring

variable {D} {s u : ℚ}

theorem edgeM_iff (h : D.Listed) (v : D.Valid) (cap : (s:ℝ) ≤ D.top)
    (eu : u = 4-s) (e : E) (P : Bool) :
    (D.edgeM u e P).out = true ↔
      branch D.top (D.K (D.i e)) (D.K (D.j e)) P s ∈ Icc (D.lo e:ℝ) (D.hi e:ℝ) := by
  have ht := v.top_lt h
  have cast : (u:ℝ) = 4-s := by rw [eu]; push_cast; rfl
  have pos : 0 < u := by
    have p : 0 < (u:ℝ) := by rw [cast]; exact sub_pos.mpr (cap.trans_lt ht)
    exact_mod_cast p
  apply gateM_iff pos
  · rw [cast]
    exact branch_circle (v.hK _) (v.hK _) ht (v.top_le h _) (v.top_le h _) cap P
  rw [cast]
  exact branch_side _ _ _ cap ht

theorem probeM_iff (h : D.Listed) (v : D.Valid) (cap : (s:ℝ) ≤ D.top) (e : E) :
    (D.probeM e s).out = true ↔
      ∃ P, branch D.top (D.K (D.i e)) (D.K (D.j e)) P s ∈ Icc (D.lo e:ℝ) (D.hi e:ℝ) := by
  change ((D.edgeM (4-s) e true).out || (D.edgeM (4-s) e false).out) = true ↔ _
  rw [Bool.or_eq_true,edgeM_iff h v cap rfl,edgeM_iff h v cap rfl,Bool.exists_bool,or_comm]

theorem flags_iff (h : D.Listed) (v : D.Valid) (cap : (s:ℝ) ≤ D.top) (b : J → Bool) :
    (∀ e ∈ D.es, D.flags s e (b (D.i e) == b (D.j e)) = true) ↔ D.accepts b s := by
  exact forall_congr' fun e => forall_congr' fun _ => edgeM_iff h v cap rfl e _

theorem fixedM_iff [DecidableEq J] (h : D.Listed) (v : D.Valid) (cap : (s:ℝ) ≤ D.top) :
    (D.fixedM s).out = true ↔ ∃ b, D.accepts b s := by
  change (parityWithM D.xs D.es D.i D.j (D.edgeM (4-s))).out = true ↔ _
  rw [parityWithM_iff _ _ _ _ _ h.2]
  exact exists_congr (flags_iff h v cap)

theorem obstruction (h : D.Listed) (v : D.Valid) (cap : (s:ℝ) ≤ D.top) :
    (∃ b, D.accepts b s) ↔ ∀ x, ¬ ParityWalk D.es D.i D.j (D.flags s) x x true := by
  rw [← parity_walk_iff]
  exact exists_congr fun b => (flags_iff h v cap b).symm

assert_kernel_only edgeM_iff
assert_kernel_only probeM_steps
assert_kernel_only probeM_iff
assert_kernel_only fixedM_steps
assert_kernel_only fixedM_iff
assert_kernel_only obstruction
end TetraStereo.Combinatorics.Universal.Flip.Fan.Data
