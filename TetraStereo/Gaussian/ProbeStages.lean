import TetraStereo.Gaussian.ProbeFinite
import TetraStereo.Gaussian.ShearFrames
import Mathlib.Tactic.Abel

/-!
# Graviterra — the universal finite bound for repeated tensor shears

The proof uses the actual action on the exterior tensor space of each
frame. For any two integer exponents a and b, if 2^k divides 2(a-b)
and k ≤ N, every probe moves by at most 1-k/N. This includes probes
coupling different frames and probes chosen afresh at every depth.
-/

noncomputable section
namespace Graviterra.Probe.FiniteStage

open Shear Function

section
variable {V W : Type} [AddCommGroup V] [AddCommGroup W]
  {A B : AddMonoid.End V} {C D : AddMonoid.End W} {d b c : ℤ}

def Divided (d : ℤ) (A B : AddMonoid.End V) :=
  ∃ H : AddMonoid.End V, ∀ x, A x = B x + d • H x

lemma Divided.diagonal (h : Divided d A B) (i : Divided d C D) :
    Divided d (diag A C) (diag B D) := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨S,hs⟩ := i
  exact ⟨diag R S,fun x => Prod.ext (hr x.1) (hs x.2)⟩

lemma Divided.plane (h : Divided d A B) (e : d ∣ b - c) :
    Divided d (step A 1 b) (step B 1 c) := by
  obtain ⟨R,hr⟩ := h
  obtain ⟨t,ht⟩ := e
  have w : b = c + d*t := (sub_eq_iff_eq_add.mp ht).trans (add_comm ..)
  refine ⟨pair R (t • A + c • R),fun z => Prod.ext (hr z.1) ?_⟩
  change (1:ℤ) • A z.2 + b • A z.1 = (1:ℤ) • B z.2 + c • B z.1 +
    d • (R z.2 + (t • A z.1 + c • R z.1))
  have e' : c • A z.1 = c • B z.1 + d • c • R z.1 := by
    rw [hr z.1,smul_add,smul_comm c d]
  rw [one_smul,one_smul,hr z.2,w,add_smul,mul_smul,e',smul_add d,smul_add d]
  abel

lemma Divided.extend (h : Divided d A B) (e : d ∣ b - c) :
    Divided d (affineSlot A 1 b) (affineSlot B 1 c) := by
  have u := (h.plane (show d ∣ (0:ℤ)-0 by simp)).diagonal (h.plane e)
  exact u.diagonal u

theorem divided (N m : ℕ) (e : d ∣ b - c) :
    Divided d (T N 1 b m) (T N 1 c m) := by
  induction m with
  | zero =>
    refine ⟨0,fun x => ?_⟩
    change x = x + d • (0 : Stage N 0)
    rw [smul_zero,add_zero]
  | succ _ ih => exact ih.extend e

end

lemma annihilated (N m : ℕ) : ∀ x : Stage N m, (2^N : ℕ) • x = 0 := by
  induction m with
  | zero =>
    change ∀ x : ZMod (2^N), (2^N : ℕ) • x = 0
    intro x
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  | succ m ih =>
    have e (x : Stage N m × Stage N m) : (2^N : ℕ) • x = 0 := Prod.ext (ih _) (ih _)
    have h (x : Half (Stage N m)) : (2^N : ℕ) • x = 0 := Prod.ext (e _) (e _)
    exact fun x => Prod.ext (h x.1) (h x.2)

variable (I : Type) (N m : ℕ)

def translate (a : ℤ) := repeatFrame I (T N 1 (a*2) m)

theorem powers (a : ℕ) :
    translate I N m a = (repeatFrame I (U N m))^a := by
  rw [← T_U,← map_pow,T_power]
  rfl

theorem translate_add (a b : ℤ) :
    translate I N m a * translate I N m b = translate I N m (a+b) := by
  unfold translate
  rw [← map_mul,T_mul,one_mul,one_mul,add_mul]

theorem translate_zero : translate I N m 0 = 1 := by
  unfold translate
  rw [zero_mul,T_one,map_one]

theorem translate_bij (a : ℤ) : Bijective (translate I N m a) := by
  have inv (b : ℤ) : LeftInverse (translate I N m (-b)) (translate I N m b) := by
    intro x
    change (translate I N m (-b) * translate I N m b) x = x
    rw [translate_add,neg_add_cancel,translate_zero]
    rfl
  refine ⟨(inv a).injective,?_⟩
  have h := (inv (-a)).surjective
  rwa [neg_neg] at h

variable {I N m} [Finite I] [Nonempty I]

theorem arbitrary_probe (P : AddSubgroup (I → Stage N m)) (a b : ℤ)
    (hN : 0 < N) {k : ℕ} (hk : k ≤ N) (h : (2:ℤ)^k ∣ 2*(a-b)) :
    gap (P.map (translate I N m a)) (P.map (translate I N m b)) ≤ 1 - (k:ℝ)/N := by
  letI : Nontrivial (Stage N m) := by
    apply Finite.one_lt_card_iff_nontrivial.mp
    rw [card_stage]
    exact one_lt_pow₀ (by decide) (by positivity)
  have e : (2:ℤ)^k ∣ a*2 - b*2 := by rwa [← sub_mul,mul_comm (a-b)]
  obtain ⟨C,hc⟩ := divided N m e
  refine upper P (C := repeatFrame I C) hN hk
    (fun _ => funext fun _ => annihilated N m _)
    (translate_bij I N m a).1 (translate_bij I N m b).1 ?_
  intro x
  funext i
  change T N 1 (a*2) m (x i) =
    T N 1 (b*2) m (x i) + (2^k : ℕ) • C (x i)
  rw [hc,← natCast_zsmul (C (x i)) (2^k)]
  simp only [Nat.cast_pow,Nat.cast_ofNat]

#print axioms divided
#print axioms annihilated
#print axioms powers
#print axioms translate_add
#print axioms translate_bij
#print axioms arbitrary_probe

end Graviterra.Probe.FiniteStage
