import TetraStereo.Combinatorics.FourPanel
import TetraStereo.Combinatorics.FourSeparation

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

variable {S : Type} [Fintype S] {r : S → Fin p} {c : S → Fin q} {e h : ℕ}

def Supplier (r : S → Fin p) (e : ℕ) (w : S → Bool) : Prop :=
  ∃ K : Finset (Fin p), 0 < K.card ∧ K.card < p ∧ errors (mask r K) w ≤ e

def Decodes {R : Type} (r : S → Fin p) (c : S → Fin q) (e : ℕ)
    (f : (S → Bool) → R) : Prop :=
  ∃ d : R → Prop, (∀ w, Supplier r e w → d (f w)) ∧
    (∀ w, Supplier c e w → ¬ d (f w))

theorem exists_decoder (hp : 2 ≤ p) (pq : p < q) (a : Uniform r c h)
    (budget : 2*e < h*(p+q-2)) : Decodes r c e (observe r c h) := by
  refine ⟨chooseRow p q,?_,?_⟩
  · rintro w ⟨K,lo,hi,lossK⟩
    exact ⟨panel r c h w,K,panel_legal a w,near_of_errors a K lo hi (by omega),rfl⟩
  rintro w ⟨L,lo,hi,lossL⟩ ⟨x,K,hx,u,eq⟩
  have v := near_of_errors (w := w) a.swap L lo hi
    (by rw [Nat.add_comm q p]; omega)
  rw [panel_swap] at v
  exact separation hp pq hx (panel_legal a w) u v eq

private theorem midpoint (v w : S → Bool) (h : errors v w ≤ 2*e) :
    ∃ z, errors v z ≤ e ∧ errors w z ≤ e := by
  classical
  let s := univ.filter fun i => v i ≠ w i
  change s.card ≤ 2*e at h
  obtain ⟨t,sub,sz⟩ := exists_subset_card_eq (min_le_right e s.card)
  let z := fun i => if i ∈ t then w i else v i
  have l : (univ.filter fun i => v i ≠ z i) = t := by
    ext i
    by_cases a : i ∈ t
    · simp [z,a,(mem_filter.mp (sub a)).2]
    simp [z,a]
  have b : (univ.filter fun i => w i ≠ z i) = s \ t := by
    ext i
    by_cases a : i ∈ t <;> simp [z,s,a,ne_comm]
  refine ⟨z,?_,?_⟩
  · rw [errors,l,sz]; exact min_le_left _ _
  rw [errors,b,card_sdiff_of_subset sub,sz]
  omega

theorem single_gap (a : Uniform r c h) (i : Fin p) (j : Fin q) :
    errors (mask r {i}) (mask c {j}) = h*(p+q-2) := by
  have hp : 0 < (h:ℝ) := by exact_mod_cast a.pos
  have eq (u : Fin p) (v : Fin q) :
      panel r c h (mask c {j}) u v = if v = j then 1 else 0 := by
    have t : (∑ s ∈ cell r c u v, raw s (mask c {j})) =
        ∑ _s ∈ cell r c u v, (if v=j then (1:ℝ) else 0) := by
      exact sum_congr rfl fun s hs => by simp [raw,mask,(mem_filter.mp hs).2]
    rw [panel,t,sum_const,nsmul_eq_mul,a.equal]
    split <;> simp [hp.ne']
  have f (u : Fin p) : row (panel r c h (mask c {j})) u = 1 := by simp [row,eq]
  have g := loss_eq a (mask c {j}) {i}
  simp only [loss,mass,f,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,card_singleton,Nat.cast_one,one_mul] at g
  have e := (div_eq_iff hp.ne').mp g.symm
  have t : 2 ≤ p+q := by have := i.isLt; have := j.isLt; omega
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul,Nat.cast_sub t,Nat.cast_add,e]
  push_cast
  ring

/-- Even the original labeled sites fail at the first excluded radius. -/
theorem no_instrument (hp : 2 ≤ p) (pq : p < q) (a : Uniform r c h)
    (fail : h*(p+q-2) ≤ 2*e) {R : Type} (f : (S → Bool) → R) : ¬Decodes r c e f := by
  let i : Fin p := ⟨0,by omega⟩
  let j : Fin q := ⟨0,by omega⟩
  obtain ⟨w,u,v⟩ := midpoint _ _ ((single_gap a i j).le.trans fail)
  rintro ⟨d,l,b⟩
  exact b w ⟨{j},by simp,by simp; omega,v⟩ (l w ⟨{i},by simp,by simp; omega,u⟩)

/-- Equivalence of anonymous four-site observation and full labelled access. -/
theorem optimal (hp : 2 ≤ p) (pq : p < q) (a : Uniform r c h) (e : ℕ) :
    FourSite raw (observe r c h) ∧
    (Decodes r c e (observe r c h) ↔ 2*e < h*(p+q-2)) ∧
    (Decodes r c e (observe r c h) ↔ Decodes r c e id) := by
  have iff : Decodes r c e (observe r c h) ↔ 2*e < h*(p+q-2) :=
    ⟨fun d => lt_of_not_ge fun f => no_instrument hp pq a f _ d, exists_decoder hp pq a⟩
  refine ⟨observe_order _ _ _,iff,?_,?_⟩
  · rintro ⟨d,x,y⟩; exact ⟨d ∘ observe r c h,x,y⟩
  exact fun g => iff.mpr (lt_of_not_ge fun f => no_instrument hp pq a f _ g)

assert_kernel_only optimal
assert_kernel_only no_instrument

end
end TetraStereo.Four
