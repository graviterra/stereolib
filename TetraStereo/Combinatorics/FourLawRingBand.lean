import TetraStereo.Combinatorics.FourLawPrimitiveTen
import TetraStereo.Combinatorics.FourLawPrimeEvidence

/-! Two pairs can be read as a four-site channel by summing the
relative starting point. This forces a short list of residues. -/
namespace TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
open Finset Select Reduction
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {p : ℕ} [Fact p.Prime] {v : ZMod p → Bool} {g : Steps p}

theorem pair_product (v : ZMod p → Bool) (x y : ZMod p) (d : Steps p) :
    profile v d x * profile v d y =
    ∑ a : ZMod p, light 4 v d ⟨[0,x,a,a+y],by simp⟩ := by
  unfold profile Select.read light feature trans
  simp only [Complex.ofReal_sum]
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm (f := fun a b => (product [0,x,a,a+y]
    (step b 1 (orient false (step 0 d.toMul.val v))) : ℂ))]
  refine sum_congr rfl fun b _ => ?_
  conv_lhs => rw [← Equiv.sum_comp (Equiv.addLeft b)]
  refine sum_congr rfl fun a _ => ?_
  simp only [cons_prod,nil_prod,step,Equiv.coe_addLeft,mul_one,add_zero,
    ← add_assoc,Complex.ofReal_mul]
  ring

theorem sum_seen {i j : ZMod p} {s t : AddChar (Steps p) ℂ}
    (ns : coeff (profile v) s i ≠ 0) (nt : coeff (profile v) t j ≠ 0) :
    Seen v 4 (s+t) := by
  by_contra bad
  apply mul_ne_zero ns nt
  unfold coeff
  rw [sum_mul]
  simp_rw [mul_sum]
  have aux (d : Steps p) :
      ∑ a, s d * profile v d i * (t a * profile v a j) =
      ∑ r, t r * ((s+t) d * (profile v d i * profile v (r+d) j)) := by
    conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight d)]
    refine sum_congr rfl fun r _ => ?_
    simp only [Equiv.coe_addRight,AddChar.map_add_eq_mul,AddChar.add_apply]
    ring
  simp_rw [aux]
  rw [sum_comm]
  refine sum_eq_zero fun r _ => ?_
  rw [← mul_sum]
  apply mul_eq_zero_of_right
  have m (d : Steps p) : profile v (r+d) j = profile v d (j*r.toMul.val) :=
    congrArg Complex.ofReal (change_step v j d.toMul r.toMul)
  simp_rw [m,pair_product,mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun a _ => ?_
  exact by_contra fun ne => bad ⟨⟨[0,i,a,a+j*r.toMul.val],by simp⟩,ne⟩

def Quiet (v : ZMod p → Bool) := ¬ FourthTest v (mode p 2)

theorem silent (q : Quiet v) {n : ℕ} (e : n%12 = 6) : ¬ Seen v 4 (mode p n) := by
  intro live
  apply q
  intro _
  refine ⟨n/2, by omega, by omega, ?_⟩
  rw [mode,← mul_smul, show n/2*2=n by omega]
  exact live

theorem many (dvd : 12 ∣ p-1) : 12 < p := by
  have := (Fact.out : p.Prime).one_lt
  omega

theorem at_two (dvd : 12 ∣ p-1) (two : pairFourier (ones v) 2 ≠ 0) :
    coeff (profile v) (mode p 2) 1 ≠ 0 := by
  obtain ⟨a,ha⟩ := Binary.generator (G := Steps p)
  refine negative_live 2 (fun e => ?_) two
  apply mode_pos_nontrivial a ha 2 (by decide) (by have := many dvd; omega)
  rw [e,AddChar.zero_apply]

theorem band (hp : Odd p) (dvd : 12 ∣ p-1) (two : pairFourier (ones v) 2 ≠ 0)
    (q : Quiet v) {n : ℕ} {i : ZMod p} (live : coeff (profile v) (mode p n) i ≠ 0) :
    n%12 = 0 ∨ n%12 = 2 ∨ n%12 = 10 := by
  have h : ¬ Odd n := by
    intro o
    have := even_profile _ i live
    rw [Select.rev,mode_odd hp o] at this
    norm_num at this
  rw [Nat.odd_iff] at h
  have a := at_two dvd two
  have f : n%12 ≠ 6 := fun e => silent q e ⟨⟨[0,i],by simp⟩,live⟩
  have l : n%12 ≠ 4 := by
    intro e
    apply silent (n:=n+2) q (by omega)
    rw [mode_add]
    exact sum_seen live a
  have r : n%12 ≠ 8 := by
    intro e
    apply silent (n:=n-2) q (by omega)
    have eq : mode p (n-2) = mode p n + -mode p 2 := by
      rw [← sub_eq_add_neg,eq_sub_iff_add_eq,← mode_add,Nat.sub_add_cancel (by omega)]
    rw [eq]
    exact sum_seen live ((Binary.profile_rat v).neg _ _ a)
  omega

assert_kernel_only band
#print axioms band
end
end TetraStereo.Four.Law.Spectral.Split.Fourfold.Rings
