import TetraStereo.Combinatorics.FourPulse
import TetraStereo.Combinatorics.FourSmall
import TetraStereo.Combinatorics.FourReadout
import TetraStereo.Combinatorics.FourMargin

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {x y : Grid p q} {K : Finset (Fin p)} {L : Finset (Fin q)}

private theorem pulses (hp : 4 ≤ p) (pq : p < q) (hx : Legal x) (hy : Legal y)
    (u : Near x K) (v : Near (tr y) L)
    (k : K.card = 1) (l : L.card = 1) (h : readout x = readout y)
    (w : mass x = mass y) : False := by
  have p4 : (4:ℝ) ≤ p := by exact_mod_cast hp
  have pq' : (p:ℝ)+1 ≤ q := by exact_mod_cast pq
  let a := (mass x + q - limit p q)/2
  let b := (mass x + p - limit p q)/2
  have r := (u.bounds hx).1
  have s := (v.bounds hy.tr').2
  rw [k,Nat.cast_one,one_mul] at r
  rw [mass_tr,← w,l,Nat.cast_one,one_mul] at s
  unfold limit at r s
  have ha : 1 < a := by unfold a limit; linarith
  have hb : 1 < b := by unfold b limit; linarith
  have bal : a+b = mass x+1 := by unfold a b limit; ring
  have unbal : 2*mass x ≠ (p:ℝ)*q := by
    apply ne_of_lt
    nlinarith only [s,pq',p4,mul_nonneg (show 0 ≤ (p:ℝ)-4 by linarith)
      (show 0 ≤ (q:ℝ)-3 by linarith)]
  obtain ⟨i,hi⟩ := card_eq_one.mp k
  obtain ⟨j,hj⟩ := card_eq_one.mp l
  have ox := u.close
  have oy := v.close
  simp only [loss,hi,hj,card_singleton,Nat.cast_one,one_mul,sum_singleton,
    mass_tr,← w] at ox oy
  have X := pulse_strict hx i ha hb bal (by unfold a; linarith) (by omega)
  have Y := pulse_strict hy.tr' j hb ha (by rw [mass_tr,← w,add_comm]; exact bal)
    (by unfold b limit; unfold limit at oy; linarith) (by omega)
  obtain ⟨e,f⟩ := read_levels h w unbal
  rw [tr_tr] at Y
  unfold score at X Y
  rw [e,f] at X
  exact lt_asymm X Y

private theorem oriented (hp : 2 ≤ p) (pq : p < q) (hx : Legal x) (hy : Legal y)
    (u : Near x K) (v : Near (tr y) L)
    (k : 2*K.card ≤ p) (tie : 2*K.card = p → 2*L.card ≤ q)
    (h : readout x = readout y) (w : mass x = mass y) : False := by
  have c := read_energy h w
  by_cases sm : p ≤ 3
  · exact small hp sm pq hx hy u v k w c (fun ub =>
      pair_eq (f := cube) (congrArg Report.cubes h) w ub)
  have hp' : 4 ≤ p := by omega
  by_cases one : K.card = 1 ∧ L.card = 1
  · exact pulses hp' pq hx hy u v one.1 one.2 h w
  let a := (mass x + K.card*(q:ℝ)-limit p q)/2
  let b := (mass y - L.card*(p:ℝ)+limit p q)/2
  have u' := lower hx u k pq (a := a) (by unfold a; ring)
  have v' := upper hy v (b := b) (by unfold b; ring)
  have t := v.bounds hy.tr'
  rw [mass_tr,show limit q p = limit p q by unfold limit; ring] at t
  have hk := u.lo
  have hl := v.lo
  have hl' := v.hi
  have m := quadratic (P := p) (Q := q) (k := K.card) (l := L.card)
    (W := mass x) (E := limit p q) (a := a) (b := b)
    (by exact_mod_cast hp') (by exact_mod_cast pq) (by exact_mod_cast hk) (by exact_mod_cast k)
    (by exact_mod_cast hl) (by exact_mod_cast hl')
    (by exact_mod_cast (show K.card+3 ≤ p ∨ p=4 ∧ 2*L.card ≤ q by omega))
    (by exact_mod_cast (show K.card=1 ∧ 2 ≤ L.card ∨ 2 ≤ K.card by omega))
    (by unfold limit; ring) (by unfold a; ring)
    (by unfold b; rw [w]; ring) (by unfold b; linarith) (by unfold b; linarith)
  rw [← w] at v'
  exact (ne_of_lt ((v'.trans_le m).trans_le u')) c.symm

private theorem aligned (hp : 2 ≤ p) (pq : p < q) (hx : Legal x) (hy : Legal y)
    (u : Near x K) (v : Near (tr y) L)
    (h : readout x = readout y) (w : mass x = mass y) : False := by
  by_cases s : 2*K.card ≤ p ∧ (2*K.card = p → 2*L.card ≤ q)
  · exact oriented hp pq hx hy u v s.1 s.2 h w
  have a := u.hi
  have b := v.hi
  exact oriented hp pq hx.rev' hy.rev' u.rev' v.rev'
    (by rw [card_compl,Fintype.card_fin]; omega)
    (by rw [card_compl,card_compl,Fintype.card_fin,Fintype.card_fin]; omega)
    (by rw [readout_rev,readout_rev,h]) (by rw [mass_rev,mass_rev,w])

/-- Even two *different* damaged inputs, with different hidden masks
    and arbitrary color choices, cannot have the same report. -/
theorem separation (hp : 2 ≤ p) (pq : p < q) (hx : Legal x) (hy : Legal y)
    (u : Near x K) (v : Near (tr y) L) :
    readout x ≠ readout y := by
  intro h
  rcases align h with w|w
  · exact aligned hp pq hx hy u v h w
  exact aligned hp pq hx hy.rev' u v.rev' (by rw [readout_rev,h]) w

/-- The real-valued decision rule only asks whether a row explanation exists. -/
def chooseRow (p q : ℕ) (t : Report) : Prop :=
  ∃ (x : Grid p q) (K : Finset (Fin p)), Legal x ∧ Near x K ∧ readout x = t

theorem recover (hp : 2 ≤ p) (pq : p < q) (hx : Legal x)
    (promise : (∃ K, Near x K) ∨ (∃ L, Near (tr x) L)) :
    chooseRow p q (readout x) ↔ ∃ K, Near x K := by
  constructor
  · rintro ⟨z,K,hz,u,e⟩
    rcases promise with a|⟨L,b⟩
    · exact a
    exact (separation hp pq hz hx u b e).elim
  rintro ⟨K,u⟩
  exact ⟨x,K,hx,u,rfl⟩

assert_kernel_only separation
assert_kernel_only recover

end
end TetraStereo.Four
