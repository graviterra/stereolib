import TetraStereo.Combinatorics.UniversalMolResonanceSingletAudit

/-!
# Singlets at the proposed AF₂ energy

Torrico and Plascak, arXiv:2011.12266v1, Eqs. (1) and (24).
Every witness is an integer linear combination of products of singlets
on the octahedron's edges. For each one the residual at the proposed
energy factors into a scalar linear form and a fixed integer vector.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron

noncomputable def actionR (x y z B : ℝ) (v : Config → ℝ) (s : Config) : ℝ :=
  (model.map fun e => couplings x y z e * (2 * v (swapAt s e) - v s)).sum / 4 -
    B * (twiceMz s : ℝ) * v s / 2

/-- Existence of a nonzero real singlet with the energy from Eq. (24). -/
def At24 (x y z B : ℝ) : Prop :=
  ∃ v : Config → ℝ, v ≠ 0 ∧ (∀ s, twiceMz s ≠ 0 → v s = 0) ∧
    (∀ s, ladder true v s = 0) ∧ (∀ s, ladder false v s = 0) ∧
    ∀ s, actionR x y z B v s = (-3*y/2 - z/2) * v s

/-- Five candidate singlets. Two correspond to the plane x = y. -/
def mode24 (i : Fin 5) (s : Config) : ℤ :=
  let p := fun j => amp (pos j) s
  let n' := fun j => amp (neg j) s
  ![p 0 - p 2, p 1 - p 2, -p 0 - n' 2, D s, -2*p 0 - n' 1 + 2*n' 2 - 3*n' 3] i

namespace SingletWitness

/-- Four times the exchange operator for a single class of edges. -/
def block (L : List Edge) (v : Config → ℤ) (s : Config) :=
  (L.map fun e => 2 * v (swapAt s e) - v s).sum

def a : Fin 5 → ℤ := ![0,1,1,1,1]
def b : Fin 5 → ℤ := ![0,-1,-1,-1,2]
def c : Fin 5 → ℤ := ![1,0,0,1,-3]

def image (i : Fin 5) (s : Config) : ℤ :=
  if i = 0 then block weak (mode24 i) s + 2 * mode24 i s else block strong (mode24 i) s

theorem live24 : ∀ i, ∃ s, mode24 i s ≠ 0 := by
  intro i
  have h : ∀ j, mode24 j (if j = 0 then ![false,false,true,true,false,true]
      else ![false,true,false,false,true,true]) ≠ 0 := by decide +kernel
  exact ⟨_, h i⟩

set_option maxHeartbeats 14000000 in
theorem certificate : ∀ i s,
    ladder true (mode24 i) s = 0 ∧ ladder false (mode24 i) s = 0 ∧
    twiceMz s * mode24 i s = 0 ∧
    block strong (mode24 i) s = a i * image i s ∧
    block base (mode24 i) s + 6 * mode24 i s = b i * image i s ∧
    block weak (mode24 i) s + 2 * mode24 i s = c i * image i s := by
  decide +kernel

private theorem ladder_cast (up : Bool) (v : Config → ℤ) (s : Config) :
    ladder up (fun u => (v u : ℝ)) s = (ladder (R := ℤ) up v s : ℝ) := by
  unfold ladder
  induction List.finRange 6 with
  | nil => simp
  | cons i l ih =>
    by_cases h : s i = up <;> simp [h,ih]

private theorem split_action (x y z B : ℝ) (v : Config → ℤ) (s : Config) :
    actionR x y z B (fun u => (v u : ℝ)) s =
      (x * block strong v s + y * block base v s + z * block weak v s) / 4 -
        B * (twiceMz s * v s : ℤ) / 2 := by
  simp [actionR,model,strong,base,weak,couplings,block]
  ring

/-- The residual is a product of a fixed vector and a linear form. -/
theorem residual24 (x y z B : ℝ) (i : Fin 5) (s : Config) :
    actionR x y z B (fun u => (mode24 i u : ℝ)) s =
      (-3*y/2 - z/2) * mode24 i s +
      (x * a i + y * b i + z * c i) * image i s / 4 := by
  obtain ⟨_,_,m,r,t,u⟩ := certificate i s
  rw [split_action,m,r,eq_sub_of_add_eq t,eq_sub_of_add_eq u]
  push_cast
  ring

theorem on_plane (x y z B : ℝ) (i : Fin 5) (h : x * a i + y * b i + z * c i = 0) :
    At24 x y z B := by
  refine ⟨fun s => (mode24 i s : ℝ),?_,?_,?_,?_,?_⟩
  · obtain ⟨s,e⟩ := live24 i
    intro zero
    have k : (mode24 i s : ℝ) = 0 := congrFun zero s
    exact e (Int.cast_eq_zero.mp k)
  · intro s ne
    have z0 := (mul_eq_zero.mp (certificate i s).2.2.1).resolve_left ne
    simp [z0]
  · intro s
    rw [ladder_cast,(certificate i s).1,Int.cast_zero]
  · intro s
    rw [ladder_cast,(certificate i s).2.1,Int.cast_zero]
  · intro s
    rw [residual24,h,zero_mul,zero_div,add_zero]

end SingletWitness

open SingletWitness in
theorem witness24 (x y z B : ℝ)
    (h : z = 0 ∨ x = y ∨ x - y + z = 0 ∨ x + 2*y - 3*z = 0) :
    At24 x y z B := by
  rcases h with h | h | h | h
  · apply on_plane x y z B 0
    simp [a,b,c,h]
  · apply on_plane x y z B 2
    simp [a,b,c,h]
  · apply on_plane x y z B 3
    simp [a,b,c]
    linarith
  · apply on_plane x y z B 4
    simp [a,b,c]
    linarith

assert_kernel_only SingletWitness.certificate
assert_kernel_only SingletWitness.residual24
assert_kernel_only SingletWitness.on_plane
assert_kernel_only witness24
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron
