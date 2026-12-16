import TetraStereo.Combinatorics.FourSharp
import TetraStereo.Combinatorics.FourSymmetry
import TetraStereo.Combinatorics.UniversalRecoverMomentGrid
import TetraStereo.Combinatorics.UniversalRecoverNoise
import TetraStereo.Combinatorics.UniversalRecoverNormalize

namespace TetraStereo.Four
open Finset
noncomputable section
set_option maxHeartbeats 1200000

variable {p q : ℕ}

open Combinatorics.Universal.Recover
open Combinatorics.Universal.Recover.Intrinsic
variable {n e : ℕ} [NeZero n]

def residue (pn : p ∣ n) (s : ZMod n) : Fin p :=
  ⟨s.val % p, Nat.mod_lt _ (Nat.pos_of_dvd_of_pos pn (NeZero.pos n))⟩

private def singleton (q j s : ℕ) := decide (s%q = j)
private theorem weight_one (j : Fin q) : weight q (singleton q j.val) = 1 := by
  have eq : (range q).filter (fun s => singleton q j.val s = true) = {j.val} := by
    ext s
    rw [mem_filter,mem_range,singleton,decide_eq_true_eq,mem_singleton]
    constructor
    · rintro ⟨t,h⟩
      rwa [Nat.mod_eq_of_lt t] at h
    rintro rfl
    exact ⟨j.isLt,Nat.mod_eq_of_lt j.isLt⟩
  rw [weight,eq,card_singleton]

theorem residues_uniform (pn : p ∣ n) (qn : q ∣ n) (hq : 2 ≤ q) (cop : p.Coprime q) :
    Uniform (residue pn) (residue qn) (n/(p*q)) := by
  have hp := Nat.pos_of_dvd_of_pos pn (NeZero.pos n)
  refine ⟨Nat.div_pos (Nat.le_of_dvd (NeZero.pos n) (cop.mul_dvd_of_dvd_of_dvd pn qn))
    (Nat.mul_pos hp (by omega)),?_⟩
  intro i j
  have word : Word q (singleton q j.val) := by
    refine ⟨fun k => by simp [singleton],?_⟩
    rw [weight_one]
    omega
  have t := counts_coprime cop pn qn word i
  rw [weight_one,mul_one] at t
  rw [← t,counts,cell,filter_filter]
  congr 1
  ext s
  simp [residue,Fin.ext_iff,Defect.register,singleton,and_comm]

theorem source_mask (pn : p ∣ n) {x : ℕ → Bool} (hx : Word p x) :
    mask (residue pn) (ups p x) = Defect.register n x := by
  funext i
  simp [mask,residue,ups,Defect.register,← hx.1 i.val]

theorem supplier_of_close (pn : p ∣ n) {x : ℕ → Bool} (hx : Word p x)
    {w : ZMod n → Bool} (hw : Close x w e) : Supplier (residue pn) e w := by
  refine ⟨ups p x,?_,?_,?_⟩
  · rw [ups_card]; exact hx.2.1
  · rw [ups_card]; exact hx.2.2
  rw [source_mask pn hx]
  exact hw

/-- Finite address set. Each address requests twelve scalar totals.
    Neither the hidden period nor an origin is supplied. -/
def Tests (P : ℕ → Prop) := {t : ℕ × ℕ // P t.1 ∧ P t.2 ∧ t.1 < t.2}
structure System (n : ℕ) (P : ℕ → Prop) : Prop where
  valid : ∀ p, P p → 2 ≤ p ∧ p ∣ n
  independent : ∀ p q, P p → P q → p < q → p.Coprime q

variable {P : ℕ → Prop}

def tape (s : System n P) (w : ZMod n → Bool) (t : Tests P) : Report :=
  observe (residue (s.valid _ t.property.1).2) (residue (s.valid _ t.property.2.1).2)
    (n/(t.val.1*t.val.2)) w

def Safe (n : ℕ) (P : ℕ → Prop) (e : ℕ) :=
  ∀ p q, P p → P q → p < q → 2*e < gap n p q

def Reads {R : Type} (P : ℕ → Prop) (e : ℕ) (f : (ZMod n → Bool) → R) :=
  ∃ d : R → ℕ, ∀ p x w, P p → Word p x → Close x w e → d (f w) = p

theorem channel (s : System n P) (t : Tests P) :
    FourSite raw (fun w => tape s w t) ∧
    ∀ w, tape s (fun i => !w i) t = tape s w t := by
  refine ⟨observe_order _ _ _,?_⟩
  exact observe_flip (residues_uniform _ _ (s.valid _ t.property.2.1).1
    (s.independent _ _ t.property.1 t.property.2.1 t.property.2.2))

theorem reject (s : System n P) (safe : Safe n P e) (hp : P p) (hq : P q) (pq : p < q)
    {x y : ℕ → Bool} {w v : ZMod n → Bool} (u : Word p x) (l : Word q y)
    (a : Close x w e) (b : Close y v e) : tape s w ≠ tape s v := by
  obtain ⟨p2,pn⟩ := s.valid p hp
  obtain ⟨q2,qn⟩ := s.valid q hq
  have grid := residues_uniform pn qn q2 (s.independent p q hp hq pq)
  obtain ⟨d,left,right⟩ := exists_decoder p2 pq grid (safe p q hp hq pq)
  intro eq
  have o : observe (residue pn) (residue qn) (n/(p*q)) w =
      observe (residue pn) (residue qn) (n/(p*q)) v :=
    congrFun eq (⟨(p,q),hp,hq,pq⟩ : Tests P)
  exact right _ (supplier_of_close qn l b) (o ▸ left _ (supplier_of_close pn u a))

theorem decode (s : System n P) (safe : Safe n P e) : Reads P e (tape s) := by
  classical
  let Fits := fun t p => P p ∧ ∃ x w, Word p x ∧ Close x w e ∧ tape s w = t
  refine ⟨fun t => if a : ∃ p, Fits t p then a.choose else 0,?_⟩
  intro p x w hp u a
  have h : ∃ k, Fits (tape s w) k := ⟨p,hp,x,w,u,a,rfl⟩
  dsimp only
  rw [dif_pos h]
  obtain ⟨hq,y,v,l,b,eq⟩ := h.choose_spec
  exact le_antisymm
    (le_of_not_gt fun pq => reject s safe hp hq pq u l a b eq.symm)
    (le_of_not_gt fun qp => reject s safe hq hp qp l u b a eq)

theorem required (s : System n P) {R : Type} {f : (ZMod n → Bool) → R}
    (a : Reads P e f) : Safe n P e := by
  obtain ⟨d,correct⟩ := a
  intro p q hp hq pq
  obtain ⟨p2,pn⟩ := s.valid p hp
  obtain ⟨q2,qn⟩ := s.valid q hq
  by_contra! bad
  obtain ⟨x,y,z,u,v,g,k⟩ := (ambiguity_iff (s.independent p q hp hq pq)
    pn qn p2 q2 e e).mpr (by omega)
  have l := correct p x _ hp u ((close_register (n := n) _ _ _).mpr g)
  have r := correct q y _ hq v ((close_register (n := n) _ _ _).mpr k)
  exact pq.ne (l.symm.trans r)

theorem sharp_period (s : System n P) (e : ℕ) :
    (Reads P e (tape s) ↔ Safe n P e) ∧
    (Reads P e (tape s) ↔ Reads P e (id : (ZMod n → Bool) → _)) := by
  refine ⟨⟨required s,decode s⟩,?_,fun a => decode s (required s a)⟩
  rintro ⟨d,u⟩
  exact ⟨d ∘ tape s,u⟩

assert_kernel_only sharp_period
assert_kernel_only channel

end
end TetraStereo.Four
