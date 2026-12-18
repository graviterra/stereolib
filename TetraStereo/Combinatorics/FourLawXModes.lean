import TetraStereo.Combinatorics.FourLawXResidue

namespace TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
open Finset Select
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000

variable {p n : ℕ} [Fact p.Prime] {x b : Word p}

open Polynomial

def Good (x : Word p) := marked x 1 ≠ 0 ∧ marked x 2 ≠ 0

def component (a : ZMod p) (z : ℂ) (x : Word p) : ℂ := aeval z (code a x)

variable {a : ZMod p} {z : ℂ}

theorem live (ha : IsPrimitiveRoot a (p-1)) (hz : IsPrimitiveRoot z (p-1))
    (h : Good x) {u : ℕ} (hu : u.Coprime (p-1)) :
    component a (z^u) x ≠ 0 := by
  have hn := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  intro zero
  have e := reduce_zero hn (hz.pow_of_coprime _ hu) ha (code a x) zero
  exact h.1 (by rw [← eval_code ha _ (by decide : 0 < 1),pow_one];exact e)

theorem twice (hp : Odd p) (ha : IsPrimitiveRoot a (p-1))
    (hz : IsPrimitiveRoot z (p-1)) (h : Good x) {u : ℕ} (hu : u.Coprime (p-1)) :
    component a (z^(2*u)) x ≠ 0 := by
  have d : 2 ∣ p-1 := by obtain ⟨j,e⟩ := hp;omega
  have h2 := (Fact.out : p.Prime).one_lt
  have hn : 0 < (p-1)/2 := by omega
  have he := (hz.pow_of_coprime _ hu).pow_of_dvd (by decide : 2 ≠ 0) d
  rw [← pow_mul,Nat.mul_comm u] at he
  intro zero
  have e := reduce_zero hn he (ha.pow_of_dvd (by decide) d) (code a x) zero
  exact h.2 (by rw [← eval_code ha _ (by decide : 0 < 2)];exact e)

theorem all_modes (hp : Odd p) (ha : IsPrimitiveRoot a (p-1))
    (hz : IsPrimitiveRoot z (p-1)) (h : Good x) (j : ℕ) :
    ∃ u v : ℕ, u.Coprime (p-1) ∧ component a (z^u) x ≠ 0 ∧ component a (z^v) x ≠ 0 ∧
      z^u * z^v = z^j := by
  have hn := Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
  obtain ⟨u,v,hu,hv,e⟩ := split_index hn.ne' j
  rcases e with e|e
  · exact ⟨u,v,hu,live ha hz h hu,live ha hz h hv,
      by rw [← pow_add];exact pow_eq_pow_of_modEq e hz.pow_eq_one⟩
  exact ⟨u,2*v,hu,live ha hz h hu,twice hp ha hz h hv,
    by rw [← pow_add];exact pow_eq_pow_of_modEq e hz.pow_eq_one⟩

theorem expand_component (a : ZMod p) (z : ℂ) (x : Word p) :
    component a z x = ∑ i ∈ range (p-1), z^i * (raw (a^i) x : ℂ) := by
  rw [component,code,map_sum]
  refine sum_congr rfl fun i _ => ?_
  cases e : x (a^i) <;> simp [raw,e]

assert_kernel_only all_modes

end
end TetraStereo.Four.Law.Spectral.Anchor.Resolve.Boost.Direction
