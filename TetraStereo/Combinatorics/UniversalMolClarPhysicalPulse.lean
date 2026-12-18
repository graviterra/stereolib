import TetraStereo.Combinatorics.UniversalMolClarPhysicalClasses

/-! # A single four-site parity attains the overlap bound

Both extra Z sites are spectators of the original setting. Their
product has a fixed sign on each twisted support. The selected
pair makes the signs opposite.
-/
namespace TetraStereo.Clar.Physical
open Finset Quantum Inertia Letter Matching
open scoped Classical ComplexConjugate
noncomputable section

variable {I : Type*} {E : I → I → Prop} {P Q R S : Drawing E}
  {i j a b : Sites I} {x y : Bits I}

def colour (a b : Sites I) (x : Bits I) : ℂ := Inertia.sign (x a) * Inertia.sign (x b)

theorem colour_eq (h : moves x y a = moves x y b) : colour a b x = colour a b y := by
  unfold moves at h
  unfold colour
  cases p : x a <;> cases q : x b <;> cases u : y a <;> cases v : y b <;> simp_all [Inertia.sign]

theorem colour_ne (h : moves x y a ≠ moves x y b) : colour a b x = -colour a b y := by
  unfold moves at h
  unfold colour
  cases p : x a <;> cases q : x b <;> cases u : y a <;> cases v : y b <;>
    simp_all [Inertia.sign]

theorem colour_norm (a b : Sites I) (x : Bits I) : ‖colour a b x‖ = 1 := by
  cases p : x a <;> cases q : x b <;> simp [colour,p,q,Inertia.sign]

variable [DecidableEq I]

def pulse (i j a b : Sites I) : Quantum.Word (Sites I) :=
  fun k => if k = i ∨ k = j then X else if k = a ∨ k = b then Z else Letter.one

theorem pulse_flip (i j a b : Sites I) (x : Bits I) :
    flipWord (pulse i j a b) x = turn i j x := by
  funext k
  simp only [flipWord,pulse,turn]
  split_ifs <;> rfl

theorem pulse_real (i j a b : Sites I) (k) : pulse i j a b k ≠ Y := by
  unfold pulse
  split_ifs <;> decide

variable [Fintype I]

theorem pulse_weight (h : i ≠ j) (p : outside i j a) (q : outside i j b) (n : a ≠ b) :
    Quantum.weight (pulse i j a b) = 4 := by
  have e : support (pulse i j a b) = {i,j,a,b} := by
    ext k
    simp [support,pulse]
    split_ifs <;> simp_all
    tauto
  change (support _).card = _
  rw [e]
  simp [h,p.1.symm,p.2.symm,q.1.symm,q.2.symm,n]

theorem pulse_value (p : outside i j a) (q : outside i j b) (n : a ≠ b) (x : Bits I) :
    coeff (pulse i j a b) x = colour a b x := by
  unfold coeff
  rw [←prod_subset (subset_univ ({a,b} : Finset (Sites I)))]
  · simp [pulse,p.1,p.2,q.1,q.2,n,colour,Quantum.phase,Quantum.action,Inertia.entry]
  intro k _ h
  simp at h
  simp [pulse,h.1,h.2]
  split <;> simp [Quantum.phase,Quantum.action,Inertia.entry]

theorem pulse_transition (p : outside i j a) (q : outside i j b) (n : a ≠ b)
    (s : joined P Q a b) (u : Twist P Q i j x) :
    form (Bonds.bond P.val) (Bonds.bond Q.val) (matrix (pulse i j a b)) =
      colour a b x * Star.bare P.val Q.val (xx i j) := by
  rw [form_pauli,Star.bare,mul_sum]
  simp only [pulse_value p q n,pulse_flip,xx_flip]
  refine sum_congr rfl fun y _ => ?_
  by_cases k : Star.accepts P.val y
  · by_cases l : Star.accepts Q.val (turn i j y)
    · have e := colour_eq (s _ (u.moves_iff.mp ⟨k,l⟩))
      rw [e,mul_comm _ (colour a b y)]
    simp [Star.bond_off l]
  simp [Star.bond_off k]

theorem pulse_effect (f : collision P Q R S) (p : outside i j a) (q : outside i j b) (n : a ≠ b)
    (s : joined P Q a b) (u : Twist P Q i j x) (v : Twist R S i j y)
    (d : moves x y a ≠ moves x y b) :
    ‖contrast (vector (state P Q R S)) (vector (state R S P Q)) (matrix (pulse i j a b))‖ =
      2 * Star.overlap P.val Q.val := by
  have c : Star.Connected P.val Q.val (xx i j) := (twist_iff ..).mp ⟨x,u⟩
  rw [transition _ _ _ _ _ (xz_symmetric (pulse_real _ _ _ _)),pulse_transition p q n s u,
    pulse_transition p q n (f.join s) v,←f.bare,colour_ne d,neg_mul,sub_eq_add_neg,←neg_add,←two_mul,
    norm_neg,norm_mul,Complex.norm_ofNat,norm_mul,colour_norm,one_mul,c.bare_norm]

assert_kernel_only pulse_weight
assert_kernel_only pulse_value
assert_kernel_only pulse_transition
assert_kernel_only pulse_effect
end
end TetraStereo.Clar.Physical
