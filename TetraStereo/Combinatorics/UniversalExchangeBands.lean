import TetraStereo.Combinatorics.UniversalExchangePolygon
import TetraStereo.Combinatorics.UniversalExchangeLocal

/-! # Open geometric constraints for a cycle with one pendant at every site -/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
open UniversalStereo Set

/-- The two distance bands are separated by a forbidden closed interval.
No angle, torsion, absolute pose or exact distance is specified. -/
abbrev Site (n : ℕ) := ZMod n × Bool
variable {n : ℕ} [NeZero n]

def vertices (n : ℕ) := (List.range n).map fun i : ℕ => (i : ZMod n)
def atoms (n : ℕ) := (vertices n).product [false,true]

theorem full (i : ZMod n) : i ∈ vertices n :=
  List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.val_lt,ZMod.natCast_zmod_val i⟩

theorem cover (i : Site n) : i ∈ atoms n :=
  List.mem_product.mpr ⟨full i.1,by cases i.2 <;> simp⟩

def marking (n : ℕ) : Marking (Site n) :=
  ⟨fun _ => 0,fun i j =>
    if i.2 = j.2 then
      if i.2 = false ∧ (i.1+1 = j.1 ∨ j.1+1 = i.1) then 1 else 0
    else if i.1 = j.1 then 1 else 0⟩

omit [NeZero n] in
theorem undirected (i j : Site n) : (marking n).bond i j = (marking n).bond j i := by
  unfold marking
  by_cases h : i.2 = j.2
  · simp [h,or_comm]
  simp [h,Ne.symm h,eq_comm (a := i.1)]

def shift (t : ZMod n) : Op (Site n) :=
  ⟨(Equiv.addRight t).prodCongr (Equiv.refl Bool),false⟩

def step (n : ℕ) : Op (Site n) := shift 1

omit [NeZero n] in
theorem step_pow (k : ℕ) : (step n)^k = shift (k : ZMod n) := by
  induction k with
  | zero => exact Op.ext (Equiv.ext (fun ⟨i,b⟩ => by
      change (i,b) = (i + ((0 : ℕ) : ZMod n),b)
      simp)) (by rw [pow_zero]; rfl)
  | succ k ih =>
    rw [pow_succ',ih]
    refine Op.ext (Equiv.ext fun ⟨i,b⟩ => ?_) rfl
    change (i + k + 1,b) = (i + ((k+1 : ℕ) : ZMod n),b)
    rw [Nat.cast_succ,add_assoc]

def rod (i : ZMod n) : Expr (XYZ (Site n)) := pairSquare (i,false) (i,true)

def Fits (d : ℕ) (a : ZMod n) (x : XYZ (Site n) → ℝ) :=
  ∀ i, if d ∣ (i-a).val then 3 < (rod i).eval x else (rod i).eval x < 2

def formula (n : ℕ) (ds : List ℕ) : Formula (XYZ (Site n)) :=
  .and (compile (atoms n) []) (.any ds fun d => .any (vertices n) fun a =>
    .all (vertices n) fun i => if d ∣ (i-a).val then .lt (.rat 3) (rod i) else .lt (rod i) (.rat 2))

def space (n : ℕ) (ds : List ℕ) := domain (formula n ds)

variable {ds : List ℕ} {x y : XYZ (Site n) → ℝ} {d : ℕ} {a : ZMod n}

theorem mem_iff (x : XYZ (Site n) → ℝ) :
    x ∈ space n ds ↔ Function.Injective (decode x) ∧ ∃ d ∈ ds, ∃ a, Fits d a x := by
  change (formula n ds).Holds x ↔ _
  rw [formula,Formula.Holds,compile_iff _ _ _ cover]
  simp only [Realizes,List.not_mem_nil,false_implies,implies_true,and_true,
    Formula.holds_any,Formula.holds_all,full,true_and,true_implies]
  refine and_congr_right fun _ => exists_congr fun d => and_congr_right fun _ =>
    exists_congr fun a => forall_congr' fun i => ?_
  split <;> simp

omit [NeZero n] in
theorem decoded (t : ZMod n) (x : XYZ (Site n) → ℝ) (i : Site n) :
    decode (act (shift t) x) i = decode x (i.1-t,i.2) := by
  ext k
  have e : (shift t).perm.symm i = (i.1-t,i.2) := by
    apply (shift t).perm.symm_apply_eq.mpr
    change i = (i.1-t+t,i.2)
    rw [sub_add_cancel]
  change x ((shift t).perm.symm i,k) = x ((i.1-t,i.2),k)
  rw [e]

omit [NeZero n] in
theorem rod_shift (t i : ZMod n) (x : XYZ (Site n) → ℝ) :
    (rod i).eval (act (shift t) x) = (rod (i-t)).eval x := by
  simp only [rod,eval_pairSquare,decoded]

theorem shift_mem (t : ZMod n) (h : x ∈ space n ds) : act (shift t) x ∈ space n ds := by
  obtain ⟨inj,d,hd,a,f⟩ := (mem_iff _).mp h
  refine (mem_iff _).mpr ⟨?_,d,hd,t+a,fun i => ?_⟩
  · intro i j e
    rw [decoded,decoded] at e
    have u := inj e
    simp only [Prod.mk.injEq,sub_left_inj] at u
    exact Prod.ext u.1 u.2
  rw [rod_shift,← sub_sub]
  exact f _

theorem symmetry (t : ZMod n) : Symmetry (marking n) (space n ds) (shift t) := by
  refine ⟨⟨fun _ => rfl,fun i j => ?_⟩,fun x => ⟨shift_mem t,fun h => ?_⟩⟩
  · change (marking n).bond (i.1+t,i.2) (j.1+t,j.2) = _
    simp only [marking,add_right_comm i.1 t 1,add_right_comm j.1 t 1,add_left_inj]
  have b := shift_mem (-t) h
  have inv : shift (-t) = (shift t)⁻¹ := Op.ext (Equiv.ext (fun i => by
    apply (shift t).perm.eq_symm_apply.mpr
    change (i.1 + -t + t,i.2) = i
    rw [neg_add_cancel_right])) rfl
  rwa [inv,act_inv_act] at b

omit [NeZero n] in
theorem stays_long {D : Set (XYZ (Site n) → ℝ)}
    (safe : ∀ z ∈ D, ∀ i, 3 < (rod i).eval z ∨ (rod i).eval z < 2)
    (p : JoinedIn D x y) (i : ZMod n)
    (b : 3 < (rod i).eval x) : 3 < (rod i).eval y := by
  let U := {z | 3 < (rod i).eval z}
  let V := {z | (rod i).eval z < 2}
  have c := Energy.continuous_eval (rod i)
  have ov : IsOpen V := isOpen_lt c continuous_const
  have ou : IsOpen U := isOpen_lt continuous_const c
  have all : pathComponentIn D x ⊆ U ∪ V := by
    intro z hz
    exact safe z (pathComponentIn_subset hz) i
  rcases all p with q|q
  · exact q
  have con := (isPathConnected_pathComponentIn p.source_mem).isConnected.isPreconnected
  obtain ⟨z,_,l,r⟩ := con U V ou ov all
    ⟨x,mem_pathComponentIn_self p.source_mem,b⟩ ⟨y,p,q⟩
  exact False.elim ((by norm_num : ¬ (3:ℝ) < 2) (lt_trans l r))

theorem necessary (hd : d ∣ n) (f : Fits d a x) {k : ℕ}
    (m : Moves (marking n) (space n ds) x ((step n)^k)) : d ∣ k := by
  rw [step_pow] at m
  have b : 3 < (rod a).eval x := by simpa using f a
  have c : 3 < (rod (a+(k : ZMod n))).eval (act (shift (k : ZMod n)) x) := by
    rw [rod_shift,add_sub_cancel_right]; exact b
  have safe : ∀ z ∈ space n ds, ∀ i, 3 < (rod i).eval z ∨ (rod i).eval z < 2 := by
    intro z hz i
    obtain ⟨_,_,_,_,w⟩ := (mem_iff _).mp hz
    specialize w i
    split at w
    · exact .inl w
    exact .inr w
  have u := stays_long safe m.2.symm _ c
  specialize f (a+(k : ZMod n))
  rw [add_sub_cancel_left,ZMod.val_natCast] at f
  split at f
  · rename_i h
    exact (Nat.dvd_mod_iff hd).mp h
  linarith

assert_kernel_only full
assert_kernel_only cover
assert_kernel_only undirected
assert_kernel_only step_pow
assert_kernel_only mem_iff
assert_kernel_only decoded
assert_kernel_only rod_shift
assert_kernel_only shift_mem
assert_kernel_only symmetry
assert_kernel_only stays_long
assert_kernel_only necessary
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Exchange.Bands
