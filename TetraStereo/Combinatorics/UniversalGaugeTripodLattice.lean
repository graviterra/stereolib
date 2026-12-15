import TetraStereo.Combinatorics.UniversalGaugeTripod

/-!
# The tripods as sites of the diamond lattice

Integer triples index each of the two sublattices separately. At a B
site indexed by p, the neighboring A sites have indices p and p + eⱼ.
All lengths use squared C–C distance 3.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
open HexagonStrip
noncomputable section

abbrev Index := ℤ × ℤ × ℤ

def e : Color → Index
  | 0 => (1,0,0)
  | 1 => (0,1,0)
  | 2 => (0,0,1)

def offset : Branch → Index
  | none => 0
  | some j => e j

def linear (p : Index) : Fin 3 → ℤ := ![p.2.1+p.2.2, p.1+p.2.2, p.1+p.2.1]

def A (p : Index) : V := !₂[2*(linear p 0 : ℝ),2*(linear p 1 : ℝ),2*(linear p 2 : ℝ)]
def B (p : Index) : V := A p + top

def coord (K i : ℕ) : Index := ((i:ℤ)*K,(i:ℤ)*K,(i:ℤ)*K)

/-- B p is joined to A u by a lattice bond. -/
def Near (p u : Index) := ∃ a, u = p + offset a

variable {p q u v : Index}

theorem linear_injective : Function.Injective linear := by
  rintro ⟨a,b,c⟩ ⟨x,y,z⟩ eq
  have e₀ := congrFun eq 0
  have e₁ := congrFun eq 1
  have e₂ := congrFun eq 2
  simp [linear,Matrix.cons_val_two] at e₀ e₁ e₂
  exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem A_apply (p : Index) (j : Fin 3) : A p j = 2*(linear p j:ℝ) := by
  fin_cases j <;> rfl

theorem B_apply (p : Index) (j : Fin 3) : B p j = 2*(linear p j:ℝ)+1 := by
  rw [B,PiLp.add_apply,A_apply]
  fin_cases j <;> rfl

theorem A_injective : Function.Injective A := by
  intro p q eq
  apply linear_injective
  funext j
  have h := congrArg (fun x : V => x j) eq
  simp only [A_apply] at h
  have same : (linear p j : ℝ) = linear q j := by linarith
  exact_mod_cast same

theorem B_injective : Function.Injective B := by
  intro p q eq
  exact A_injective (add_right_cancel eq)

theorem A_ne_B (u p : Index) : A u ≠ B p := by
  intro eq
  have h := congrArg (fun x : V => x 0) eq
  simp only [A_apply,B_apply] at h
  have odd : 2*linear u 0 = 2*linear p 0+1 := by exact_mod_cast h
  omega

theorem A_coord (K i : ℕ) : A (coord K i) = center K i := by
  ext j
  rw [A_apply]
  fin_cases j <;> norm_num [coord,linear,center,Matrix.cons_val_two] <;> ring

theorem B_coord (K i : ℕ) : B (coord K i) = foot K i := by
  rw [B,A_coord,foot]

theorem B_sub_A (p : Index) (a : Branch) : B p - A (p + offset a) = axis a := by
  cases a with
  | none => simp [offset,B,axis]
  | some a =>
    ext j
    rw [PiLp.sub_apply,B_apply,A_apply]
    fin_cases a <;> fin_cases j <;>
      norm_num [linear,offset,e,axis,ray,Matrix.cons_val_two] <;> ring

theorem Near.self (p : Index) : Near p p := ⟨none,by simp [offset]⟩

theorem Near.step (p : Index) (j : Color) : Near p (p + e j) := ⟨some j,rfl⟩

theorem Near.sq (h : Near p u) : ‖B p - A u‖^2 = 3 := by
  obtain ⟨a,rfl⟩ := h
  rw [B_sub_A,axis_sq]

private theorem axis_bend {a b : Branch} (ne : a ≠ b) :
    Bend (.exactly (-1/3)) (axis a) (axis b) := by
  have t := tetra one_pos 0 0 ne
  have unit (c : Branch) : scale 1 c = 1 := by cases c <;> rfl
  simpa only [terminal,add_sub_cancel_left,unit,one_smul] using t

/-- Any two incident edges at an A site have tetrahedral angle. -/
theorem Near.bendA (h : Near p u) (k : Near q u) (ne : p ≠ q) :
    Bend (.exactly (-1/3)) (B p - A u) (B q - A u) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,k⟩ := k
  have ha : B p - A u = axis a := by rw [h,B_sub_A]
  have hb : B q - A u = axis b := by rw [k,B_sub_A]
  rw [ha,hb]
  apply axis_bend
  rintro rfl
  exact ne (add_right_cancel (h.symm.trans k))

/-- Any two incident edges at a B site have tetrahedral angle. -/
theorem Near.bendB (h : Near p u) (k : Near p v) (ne : u ≠ v) :
    Bend (.exactly (-1/3)) (A u - B p) (A v - B p) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := k
  have ab : a ≠ b := fun e => ne (by rw [e])
  rw [← neg_sub,← neg_sub (B p) (A (p + offset b)),B_sub_A,B_sub_A]
  simpa only [Bend,norm_neg,inner_neg_left,inner_neg_right,neg_neg] using axis_bend ab

assert_kernel_only A_injective
assert_kernel_only B_injective
assert_kernel_only A_ne_B
assert_kernel_only A_coord
assert_kernel_only B_coord
assert_kernel_only B_sub_A
assert_kernel_only Near.sq
assert_kernel_only Near.bendA
assert_kernel_only Near.bendB
end
end TetraStereo.Combinatorics.UniversalStereo.Gauge.Tripod
