import TetraStereo.Combinatorics.UniversalMolClarStripeRank

/-! # A repeated binary column is already a pure-state obstruction

Two different doubles with identical transition partitions produce
equal one-axis intensities by a sum of two squares. If a drawing
can be held in common, disjoint supports give an entire circle.
-/
namespace TetraStereo.Clar.Stripe
open Finset Columns MvPolynomial Equiv
open scoped Classical ComplexConjugate
noncomputable section
variable {I : Type*} [Fintype I] {E : I → I → Prop} {d e : Double E}

theorem column_inj (c : Chart E) : Function.Injective (column (E := E)) := by
  intro d e eq
  by_contra n
  have a := triangular c (d := d) (e := e) (by rw [←eq];exact diagonal c d) (Ne.symm n)
  exact (triangular c (d := e) (e := d) (by rw [eq];exact diagonal c e) n).not_ge a.le

def sumPair (d : Double E) := dimer (pair d).1 + dimer (pair d).2
def diffPair (d : Double E) := dimer (pair d).1 - dimer (pair d).2
def witness (d e : Double E) := sumPair d + C Complex.I * diffPair e

theorem diff_in (e : Double E) : BondSpace E (diffPair e) := by
  rw [diffPair,sub_eq_add_neg,←neg_one_mul (dimer _),←map_one C,←map_neg]
  exact .add (.atom ⟨_,e.property.choose_spec.1,rfl⟩)
    (.scale _ (.atom ⟨_,e.property.choose_spec.2.1,rfl⟩))

theorem witness_in (d e : Double E) : BondSpace E (witness d e) :=
  .add (.add (.atom ⟨_,d.property.choose_spec.1,rfl⟩)
    (.atom ⟨_,d.property.choose_spec.2.1,rfl⟩)) (.scale _ (diff_in _))

theorem squares (d e : Double E) :
    normSq (witness d e) = sumPair d ^ 2 + diffPair e ^ 2 := by
  have cc : bar (C Complex.I : Poly (Sites I)) = -C Complex.I := by simp [bar]
  have sq : (C Complex.I : Poly (Sites I)) ^ 2 = -1 := by
    rw [←map_pow,Complex.I_sq,map_neg,map_one]
  have a : bar (sumPair d) = sumPair d := by simp [sumPair,bar_dimer]
  have b : bar (diffPair e) = diffPair e := by simp [diffPair,bar_dimer]
  simp only [normSq,witness,map_add,map_mul,cc,a,b]
  linear_combination -(diffPair e)^2 * sq

theorem contrast (d e : Double E) :
    normSq (witness d e) - normSq (witness e d) = 4 * (column d - column e) := by
  rw [squares,squares]
  unfold sumPair diffPair column
  ring

theorem collision (c : Chart E) (different : d ≠ e) (same : entry d = entry e) :
    ¬Ear.Coincide E := by
  intro h
  have t : Ear.Test Ear.Equal (witness d e) (witness e d) := by
    intro z
    have k := congrArg (eval (pt z)) (contrast d e)
    simp only [map_sub,map_mul,corner,same,sub_self,mul_zero,normSq,
      evalBar (realGrid (point_grid z))] at k
    exact square_eq.mp (sub_eq_zero.mp k)
  have s := (Ear.coincide_iff.mp h) _ _ (witness_in d e) (witness_in e d) t
  have k := contrast d e
  have nz : (4 : Poly (Sites I)) ≠ 0 := by
    intro h4
    have z := congrArg (eval (fun _ => 0)) h4
    rw [map_ofNat,map_zero] at z
    norm_num at z
  rw [s,sub_self] at k
  exact different (column_inj c (sub_eq_zero.mp ((mul_eq_zero.mp k.symm).resolve_left nz)))

theorem shared (c : Chart E) {P Q R : Perm I} (hp : Allowed E P)
    (hq : Allowed E Q) (hr : Allowed E R) (n : Q ≠ R)
    (same : ∀ z, (fits P z ∧ fits Q z) ↔ (fits P z ∧ fits R z)) : Ear.CircleFamily E := by
  have h : BondSpace E (dimer Q - dimer R) := by
    unfold BondSpace
    rw [sub_eq_add_neg,←neg_one_mul (dimer _),←map_one C,←map_neg]
    exact .add (.atom ⟨_,hq,rfl⟩) (.scale _ (.atom ⟨_,hr,rfl⟩))
  rw [Ear.circle_iff,Ear.finite_iff]
  intro k
  have z : Ear.Test Ear.Exclusive (dimer P) (dimer Q - dimer R) := by
    intro x
    rw [map_sub,eval_dimer,eval_dimer,eval_dimer]
    by_cases a : fits P x
    · have b : fits Q x ↔ fits R x := by simpa [a] using same x
      exact .inr (by simp [b])
    · exact .inl (if_neg a)
  rcases k _ _ (.atom ⟨P,hp,rfl⟩) h z with bad|bad
  · have a := congrArg (eval (pt (fun _ => false))) bad
    simp [eval_dimer,fits] at a
  have diff := sub_eq_zero.mp bad
  obtain ⟨x,hx⟩ := Matching.isolated c ⟨Q,hq⟩
  have f := (hx ⟨Q,hq⟩).mpr rfl
  have g : ¬ fits R x := fun a => n (congrArg Subtype.val ((hx ⟨R,hr⟩).mp a)).symm
  have eq := congrArg (eval (pt x)) diff
  rw [eval_dimer,eval_dimer,if_pos f,if_neg g] at eq
  exact one_ne_zero eq

assert_kernel_only collision
assert_kernel_only shared
end
end TetraStereo.Clar.Stripe
