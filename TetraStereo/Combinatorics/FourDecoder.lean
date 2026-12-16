import TetraStereo.Combinatorics.FourCounter

namespace TetraStereo.Four
open Finset
section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {n k : ℕ} [NeZero n] {w v : ZMod n → Bool}

open Combinatorics.Universal.Recover Combinatorics.Universal.Recover.Intrinsic

abbrev Counts (n : ℕ) := ZMod n → ZMod n → ZMod n → ℕ
def sample (p : ℕ) (u : ZMod n → Bool) (i : ℕ) := u (↑(i%p))

/-- A finite reference decoder. Deliberately exhaustive, with no search over
    real numbers or unbounded functions. The observation is the only input
    beyond the public length, candidate set and error budget. -/
def accepts (p e : ℕ) (r : Counts n) : Bool :=
  decide (∃ u z : ZMod n → Bool,
    0 < ((range p).filter fun i => sample p u i = true).card ∧
    ((range p).filter fun i => sample p u i = true).card < p ∧
    (univ.filter fun i : ZMod n => sample p u i.val ≠ z i).card ≤ e ∧
    fourBits z = r)

def candidates (C : Finset ℕ) (e : ℕ) (r : Counts n) : Finset ℕ :=
  C.filter (fun p => accepts p e r = true)

def answer (C : Finset ℕ) (e : ℕ) (r : Counts n) : ℕ :=
  (candidates C e r).sum id

theorem accepts_iff (pn : p ∣ n) (e : ℕ) (r : Counts n) :
    accepts p e r = true ↔ ∃ x z, Word p x ∧ Close x z e ∧ fourBits z = r := by
  rw [accepts,decide_eq_true_eq]
  constructor
  · rintro ⟨u,z,l,b,d,h⟩
    exact ⟨sample p u,z,⟨fun i => by simp [sample],l,b⟩,d,h⟩
  rintro ⟨x,z,u,l,h⟩
  let y : ZMod n → Bool := fun i => x i.val
  have t : sample p y = x := by
    funext i
    have lt := (Nat.mod_lt i (Nat.pos_of_dvd_of_pos pn (NeZero.pos n))).trans_le
      (Nat.le_of_dvd (NeZero.pos n) pn)
    unfold sample y
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt lt]
    exact (u.1 _).symm
  refine ⟨y,z,?_⟩
  rw [t]
  exact ⟨u.2.1,u.2.2,l,h⟩

theorem counter_exact {P : ℕ → Prop} (valid : ∀ p, P p → 2 ≤ p ∧ p ∣ n) (e : ℕ) :
    Reads P e (fourBits (n := n)) ↔ System n P ∧ Safe n P e := by
  rw [← (universal_four valid e).1]
  exact ⟨transfer (fun _ _ => fourBits_iff.mpr),transfer (fun _ _ => fourBits_iff.mp)⟩

theorem singleton_answer {C : Finset ℕ} (s : System n (· ∈ C)) {e : ℕ}
    (safe : Safe n (· ∈ C) e) {x : ℕ → Bool} (a : p ∈ C) (u : Word p x) (h : Close x w e) :
    candidates C e (fourBits w) = {p} := by
  obtain ⟨d,ok⟩ := (counter_exact s.valid e).mpr ⟨s,safe⟩
  ext q
  rw [candidates,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hq,r⟩
    obtain ⟨y,z,m,b,eq⟩ := (accepts_iff (s.valid _ hq).2 _ _).mp r
    exact (ok q y z hq m b).symm.trans ((congrArg d eq).trans (ok p x w a u h))
  rintro rfl
  exact ⟨a,(accepts_iff (s.valid _ a).2 _ _).mpr ⟨x,w,u,h,rfl⟩⟩

theorem reference_decoder {C : Finset ℕ} (s : System n (· ∈ C)) {e : ℕ}
    (safe : Safe n (· ∈ C) e) {x : ℕ → Bool} (a : p ∈ C) (u : Word p x) (h : Close x w e) :
    answer C e (fourBits w) = p := by
  rw [answer,singleton_answer s safe a u h,sum_singleton];rfl

assert_kernel_only reference_decoder

end
end TetraStereo.Four
