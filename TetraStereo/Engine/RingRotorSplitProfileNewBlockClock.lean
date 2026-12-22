import TetraStereo.Engine.RingRotorSplitProfileNewBlockError

/-!
# Three-block certificates for the actual finite or infinite clock

A clock S has ratio exp(S(i+1)−S(i)). The horizon may be any finite
length covering the three blocks, or the full infinite record.
-/
set_option autoImplicit false
noncomputable section
open Filter Set Real
open scoped Topology
namespace TetraStereo.Engine.RingSaddle.Profile
open Inverse
namespace Block

variable {a : ℝ} {S : ℕ → ℝ} {i j u w n : ℕ} {N : Option ℕ}
variable {l h ε s : ℝ}

def clock (ha : 0 < a) (S : ℕ → ℝ) (i : ℕ) : Pair :=
  ⟨exp (S (i+1)-S i),a,exp_pos _,ha⟩

def covers (k : ℕ) (N : Option ℕ) := ∀ m, N = some m → k ≤ m

def tail (ha : 0 < a) (S : ℕ → ℝ) (i : ℕ) : Option ℕ → Curve
  | none => infoAt (clock ha S) i
  | some m => window (clock ha S) i (m-i)

theorem covers.mono (hn : covers j N) (h : i ≤ j) : covers i N :=
  fun m hm => h.trans (hn m hm)

theorem regular (ha : 0 < a) (S : ℕ → ℝ) (hn : covers 1 N) :
    Source (tail ha S 0 N) ∧ Admissible (tail ha S 0 N) := by
  cases N with
  | none => exact ⟨infinite_source _,infinite_admissible _ (a := a) (fun _ => rfl)⟩
  | some m =>
    have h := hn m rfl
    have hp (k i : ℕ) : ∀ p ∈ Inverse.segment (clock ha S) i k, p.v = a := by
      induction k generalizing i with
      | zero => simp [Inverse.segment]
      | succ k ih =>
        rw [Inverse.segment]
        exact List.forall_mem_cons.mpr ⟨rfl,ih _⟩
    cases m with
    | zero => omega
    | succ m =>
      rw [tail,Nat.sub_zero,← segment_record,Inverse.segment]
      exact ⟨finite_source _ _,finite_admissible _ _ (hp (m+1) 0)⟩

theorem stage (ha : 0 < a) (S : ℕ → ℝ) (hij : i ≤ j) (hn : covers j N) (s : ℝ) :
    Stage (direct a S i j) (resistance S i j/exp (2*s))
      (exp (S i)^2 * tail ha S i N (exp (-2*s)))
      (exp (S j)^2 * tail ha S j N (exp (-2*s))) := by
  have he : resistance S i j/exp (2*s) = exp (-2*s)*resistance S i j := by
    rw [neg_mul,exp_neg,div_eq_mul_inv,mul_comm]
  rw [he]
  apply stages ha.le (exp_pos _).le S
    (fun i => tail ha S i N (exp (-2*s))) _ hij
  · intro k hk
    cases N with
    | none => exact unfold_infoAt _ _ _ (exp_pos _)
    | some m =>
      have hm := hn m rfl
      rw [tail,tail,show m-k = m-(k+1)+1 by omega,window]
      rfl
  · intro k
    cases N with
    | none => exact (info_regular _ _).1 _ (exp_pos _)
    | some m => exact (window_regular _ _ _).1 _ (exp_pos _)

/-- Geometry refers only to the indices and horizon. -/
structure Cuts (u w n : ℕ) (N : Option ℕ) : Prop where
  left : 0 < u
  mid : u < w
  right : w < n
  long : covers n N

def dominant (up : Bool) (a : ℝ) (S : ℕ → ℝ) (u w : ℕ) :=
  if up then direct a S 0 u else direct a S u w
def bottleneck (up : Bool) (S : ℕ → ℝ) (u w : ℕ) :=
  if up then resistance S u w else resistance S 0 u
def bound (up : Bool) (a : ℝ) (S : ℕ → ℝ) (u w n : ℕ) (l h : ℝ) :=
  error up (direct a S 0 u) (direct a S u w) (direct a S w n)
    (resistance S 0 u) (resistance S u w) (resistance S w n) l h

theorem Cuts.pos (d : Cuts u w n N) (ha : 0 < a) (S : ℕ → ℝ) (up : Bool) :
    0 < dominant up a S u w ∧ 0 < bottleneck up S u w := by
  cases up
  · exact ⟨direct_pos ha.le S d.mid,resistance_pos S d.left⟩
  · exact ⟨direct_pos ha.le S d.left,resistance_pos S d.mid⟩

theorem Cuts.relative (d : Cuts u w n N) (ha : 0 < a) (hS : S 0 = 0) (up : Bool)
    (hs : s ∈ Icc l h) :
    |tail ha S 0 N (exp (-2*s)) /
      cost up (dominant up a S u w) (bottleneck up S u w) s - 1| ≤
      bound up a S u w n l h := by
  have hw := d.long.mono d.right.le
  have hA := stage ha S d.left.le (hw.mono d.mid.le) s
  rw [hS,exp_zero,one_pow,one_mul] at hA
  exact Block.relative up hA (stage ha S d.mid.le hw s) (stage ha S d.right.le d.long s)
    hs (direct_pos ha.le S d.left) (direct_pos ha.le S d.mid) (direct_pos ha.le S d.right)
    (resistance_pos S d.left) (resistance_pos S d.mid) (resistance_pos S d.right)

theorem Cuts.matches (d : Cuts u w n N) (ha : 0 < a) (hS : S 0 = 0) (up : Bool)
    (hb : bound up a S u w n l h ≤ ε) (he : ε ≤ 1/2) :
    Matches (tail ha S 0 N) up (log (dominant up a S u w * bottleneck up S u w)/2)
      (log (dominant up a S u w)/2) l h ε :=
  of_cost (d.pos ha S up).1 (d.pos ha S up).2 he
    (fun _ hs => (d.relative ha hS up hs).trans hb)

assert_kernel_only regular
assert_kernel_only stage
assert_kernel_only Cuts.relative
assert_kernel_only Cuts.matches
end Block
end TetraStereo.Engine.RingSaddle.Profile
end
