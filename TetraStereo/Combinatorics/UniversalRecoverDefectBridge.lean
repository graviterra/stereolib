import TetraStereo.Combinatorics.UniversalRecoverDefectPose
import TetraStereo.Combinatorics.UniversalRecoverDistance

/-! # Spatial realizations of the registered code and single-defect recovery at 210 -/
namespace TetraStereo.Combinatorics.Universal.Recover.Defect

open Function Finset UniversalStereo HexagonStrip HexagonCage
open Choice Choice.Orbit Choice.Orbit.Exchange Choice.Orbit.Exchange.Bands
open Choice.Orbit.Exchange.Bands.UnitRing

variable {n p k : ℕ} [NeZero n] {x y : ℕ → Bool}

def register (n : ℕ) (x : ℕ → Bool) (i : ZMod n) := x i.val

theorem on_ring (hd : p ∣ n) (h : Word p x) :
    Periodic (register n x) (p : ZMod n) ∧ Mixed (register n x) := by
  constructor
  · intro i
    have e : i + (p : ZMod n) = ↑(i.val+p) := by rw [Nat.cast_add,ZMod.natCast_zmod_val]
    rw [register,register,e,ZMod.val_natCast,h.1 ((i.val+p)%n),Nat.mod_mod_of_dvd _ hd]
    rw [← h.1 (i.val+p),h.shift dvd_rfl]
  by_contra no
  have c (i : ℕ) (l : i ∈ range p) : x i = x 0 := by
    have v : (i : ZMod n).val = i := by
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt ((mem_range.mp l).trans_le
        (Nat.le_of_dvd (NeZero.pos n) hd))]
    by_contra u
    exact no ⟨i,0,by simpa [register,v] using u⟩
  have j := h.2
  cases v : x 0
  · have z : weight p x = 0 := by
      rw [weight,filter_eq_empty_iff.mpr (fun i a => by simp [c i a,v]),card_empty]
    omega
  have z : weight p x = p := by
    rw [weight,filter_true_of_mem (fun i a => (c i a).trans v),card_range]
  omega

/-- Every ideal word is realized. Its allowed shifts are precisely the
multiples of its named prime. -/
theorem realization (hn : 3 ≤ n) (h : PrimeWord n p x) :
    shape (register n x) 1 ∈ admissible n ∧
      ∀ k : ℕ, Moves (marking n) (admissible n) (shape (register n x) 1) (step n ^ k) ↔ p ∣ k := by
  obtain ⟨a,b⟩ := on_ring h.2.1 h.2.2
  exact ⟨valid hn b _,fun k => (moves_iff hn b k).trans (prime_period a b h.1)⟩

/-- The distance between any two registered words counts exactly the
pendant heights that differ in their placements, at any in-plane phases. -/
theorem height_distance (x y : ℕ → Bool) (u v : Circle) :
    (univ.filter (fun i : ZMod n => decode (shape (register n x) u) (i,true) 2 ≠
      decode (shape (register n y) v) (i,true) 2)).card = Recover.mismatch n x y := by
  have eq (i : ZMod n) : decode (shape (register n x) u) (i,true) 2 ≠
      decode (shape (register n y) v) (i,true) 2 ↔ x i.val ≠ y i.val := by
    change altitude (register n x) (i,true) ≠ altitude (register n y) (i,true) ↔ _
    cases a : x i.val <;> cases b : y i.val <;> norm_num [altitude,register,a,b]
  simp only [eq]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · exact fun i hi => mem_filter.mpr ⟨mem_range.mpr i.val_lt,(mem_filter.mp hi).2⟩
  · intro i _ j _ e
    simpa using congrArg (fun k : ℕ => (k : ZMod n)) e
  intro i hi
  obtain ⟨r,b⟩ := mem_filter.mp hi
  have e : (i : ZMod n).val = i := by rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp r)]
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩,e⟩

/-- A bit flip physically negates just one pendant height, keeping all
other coordinates fixed. -/
theorem move_one (w : ZMod n → Bool) (b : ZMod n) (u : Circle) (i : Site n) (r : Fin 3) :
    decode (shape (flip w b) u) i r =
      if i = (b,true) ∧ r = 2 then -decode (shape w u) i r else decode (shape w u) i r := by
  rcases i with ⟨i,c⟩
  fin_cases r
  · rw [if_neg (fun h => (by decide : (0 : Fin 3) ≠ 2) h.2)]
    rfl
  · rw [if_neg (fun h => (by decide : (1 : Fin 3) ≠ 2) h.2)]
    rfl
  change altitude (flip w b) (i,c) =
    if (i,c) = (b,true) ∧ (2 : Fin 3) = 2 then -altitude w (i,c) else altitude w (i,c)
  by_cases e : i = b
  · subst i
    cases c <;> cases a : w b <;> simp [altitude,flip,a]
  simp [altitude,flip,e]

/-- Without an enumeration of the 164 words, every defect and every
nonidentity shift is covered, including the minimum separation of 58. -/
theorem single_210 (h : PrimeWord 210 p x) (b : ZMod 210) (hk : ¬ 210 ∣ k) :
    let v := flip (register 210 x) b
    shape v 1 ∈ admissible 210 ∧
    ¬ Moves (marking 210) (admissible 210) (shape v 1) (step 210 ^ k) ∧
    (mismatch v (k : ZMod 210) = 2 ↔ p ∣ k) ∧
    (¬ p ∣ k → 58 ≤ mismatch v (k : ZMod 210)) ∧
    changes v (p : ZMod 210) ∩ changes v (-(p : ZMod 210)) = {b} := by
  obtain ⟨pr,hd,hw⟩ := h
  obtain ⟨a,m⟩ := on_ring hd hw
  have lo := (show ∀ i ∈ ([2,3,5,7] : List ℕ), 30 ≤ 210/i by decide) p (prime_210 pr hd)
  have r : 3 ≤ 210/p := by omega
  obtain ⟨ok,no⟩ := damaged (by decide) hd a r b
  refine ⟨ok,mt (no k).mp hk,recovered_prime pr hd a m r hk b,?_,locate_period hd a r b⟩
  intro bad
  have s := one_flip hd a r (mt (ZMod.natCast_eq_zero_iff k 210).mp hk) b
  exact le_trans (by omega : 58 ≤ 2*(210/p)-2) (s.2.1 (mt (prime_period a m pr).mp bad))

assert_kernel_only on_ring
assert_kernel_only realization
assert_kernel_only height_distance
assert_kernel_only move_one
assert_kernel_only single_210
end TetraStereo.Combinatorics.Universal.Recover.Defect
