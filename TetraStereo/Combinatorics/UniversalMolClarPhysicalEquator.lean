import TetraStereo.Combinatorics.UniversalMolClarPhysicalJoint

/-! # Product measurements attaining the joint bound

One equatorial axis and one ordinary X axis suffice. The phase
may depend on the spectator result. If the relevant coherences
are real, two ordinary X axes already attain the optimum.
-/
namespace TetraStereo.Clar.Physical.Probe
open Finset Quantum Inertia
open scoped Classical ComplexConjugate ComplexOrder
noncomputable section

def phase (u : ℂ) (t : Bool) := if t then u else 1

def rotated (u : ℂ) (o : Bool) : Product.Bra := fun x => phase u x * bra true o x

def equator (u : ℂ) (o : Two) : PairOp :=
  fun p q => projector (rotated u o.1) p.1 q.1 * projector (bra true o.2) p.2 q.2

theorem phase_complete {u : ℂ} (k : conj u * u = 1) :
    ∑ o, projector (rotated u o) = eye := by
  funext x y
  have t := congrFun (congrFun (complete true) x) y
  simp only [sum_apply,projector] at t
  simp only [sum_apply,projector,rotated,map_mul]
  calc
    _ = conj (phase u x) * phase u y * ∑ o, conj (bra true o x) * bra true o y := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => by ring)
    _ = _ := by rw [t]; cases x <;> cases y <;> simp [eye,phase,k]

theorem equator_povm {u : ℂ} (k : conj u * u = 1) : POVM (equator u) := by
  constructor
  · intro o
    let v := fun p : Two => conj (rotated u o.1 p.1 * bra true o.2 p.2)
    have e : Matrix.of (equator u o) = Spectral.density (vector v) := by
      ext p q
      simp only [Matrix.of_apply,Spectral.density_apply,gram,vector,v,Fintype.sum_unique,
        equator,projector,map_mul,starRingEnd_self_apply]
      ring
    exact e.symm ▸ Spectral.density_pos (vector v)
  · funext p q
    have h := congrFun (congrFun (phase_complete k) p.1) q.1
    have g := congrFun (congrFun (complete true) p.2) q.2
    simp only [sum_apply] at h g
    simp only [sum_apply,Fintype.sum_prod_type,equator,←mul_sum,←sum_mul,h,g]
    by_cases t : p.1 = q.1 <;> simp [eye,Prod.ext_iff,t]

theorem straight : RealEffects (equator 1) := by
  intro o p q
  simp [equator,projector,rotated,phase,real_bra _ _ _]

theorem crossed (u : ℂ) (o : Two) :
    equator u o (false,true) (true,false) =
      if o.1 = o.2 then u / 4 else -(u / 4) := by
  rcases o with ⟨a,b⟩
  cases a <;> cases b <;> simp [equator,projector,rotated,phase,bra,Dimer.d_sq] <;>
    ring_nf <;> norm_num [pow_two,Dimer.d_sq] <;> ring

variable {I : Type*} [DecidableEq I] [Fintype I] {i j : Sites I} {r s : ℕ}
  {A : Ens (Bits I) r} {B : Ens (Bits I) s}

theorem equator_atom (h : i ≠ j) (z : Bits I) (a : Supported A) (b : Supported B)
    (e : SameZ A B) {u : ℂ} (k : conj u * u = 1) (t : Two) :
    ‖contrast A B (slice i j z (equator u t))‖ =
      ‖shift A B i j z * u + conj (shift A B i j z * u)‖ / 4 := by
  rw [read_pair h z a b e,←(equator_povm k).flip t (false,true),crossed,map_mul]
  split
  · rw [map_div₀,map_ofNat,show ∀ d : ℂ, d * (u / 4) + conj d * (conj u / 4) =
      (d*u + conj d * conj u)/4 from fun _ => by ring,norm_div,Complex.norm_ofNat]
  rw [map_neg,map_div₀,map_ofNat,show ∀ d : ℂ, d * -(u / 4) + conj d * -(conj u / 4) =
      -((d*u + conj d * conj u)/4) from fun _ => by ring,norm_neg,norm_div,Complex.norm_ofNat]

theorem equator_distance (h : i ≠ j) (z : Bits I) (a : Supported A) (b : Supported B)
    (e : SameZ A B) {u : ℂ} (k : conj u * u = 1) :
    distance A B i j z (equator u) =
      ‖shift A B i j z * u + conj (shift A B i j z * u)‖ / 2 := by
  simp [distance,equator_atom h z a b e k,Fintype.card_prod,Two]
  ring

assert_kernel_only equator_povm
assert_kernel_only straight
assert_kernel_only equator_atom
assert_kernel_only equator_distance
end
end TetraStereo.Clar.Physical.Probe
