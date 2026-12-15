import TetraStereo.Combinatorics.UniversalPlaneData

/-!
# A three-row frame for Boolean literals

Every variable has its own projected coordinate, starting at 2.
The two polarities of the same variable share that projection and
have squared height one. Injectivity forces their heights to differ.
The three supplied rows consist of nonnegative integers. Entries
outside these rows are unused and set to zero.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.NAE

open HexagonStrip

abbrev Literal (n : ℕ) := Fin n × Bool
abbrev Label (n : ℕ) := Fin 3 ⊕ Literal n
abbrev Clause (n : ℕ) := Literal n × Literal n × Literal n
variable {n : ℕ}

def mate (l : Literal n) : Literal n := (l.1,!l.2)
def t (l : Literal n) : ℚ := (l.1.val:ℚ)+2

def X : Label n → ℚ
  | .inl i => if i = 1 then 1 else 0
  | .inr l => t l

def Y : Label n → ℚ
  | .inl i => if i = 2 then 1 else 0
  | .inr _ => 0

def H : Label n → ℚ
  | .inl _ => 0
  | .inr _ => 1

def data (j i : Label n) : ℚ :=
  match j with
  | .inl _ => (X i - X j)^2 + (Y i - Y j)^2 + H i
  | .inr _ => 0

def frame (n : ℕ) : Frame (Label n) :=
  ⟨data,.inl 0,.inl 1,.inl 2⟩

theorem u_one (n : ℕ) : (frame n).u = 1 := by
  norm_num [Frame.u,frame,data,X,Y,H,Fin.ext_iff]

private theorem x_eq (i : Label n) : (frame n).x i = X i := by
  rw [Frame.x,u_one]
  norm_num [Frame.dot,frame,data,X,Y,H,Fin.ext_iff]
  ring

theorem w_one (n : ℕ) : (frame n).w = 1 := by
  rw [Frame.w,u_one,x_eq]
  norm_num [frame,data,X,Y,H,Fin.ext_iff]

private theorem y_eq (i : Label n) : (frame n).y i = Y i := by
  rw [Frame.y,w_one,u_one,x_eq,x_eq]
  norm_num [Frame.dot,frame,data,X,Y,H,Fin.ext_iff]
  ring

theorem h_eq (i : Label n) : (frame n).h i = H i := by
  rw [Frame.h,u_one,w_one,x_eq,y_eq]
  norm_num [frame,data,X,Y,H,Fin.ext_iff]
  ring

def sign (b : Bool) : ℝ := if b then 1 else -1

def Z (f : Label n → Bool) : Label n → ℝ
  | .inl _ => 0
  | .inr l => sign (f (.inr l))

noncomputable def point (f : Label n → Bool) (i : Label n) : V :=
  !₂[(X i:ℝ),(Y i:ℝ),Z f i]

theorem pose_eq (f : Label n → Bool) : (frame n).pose f = point f := by
  funext i
  rw [Frame.pose,x_eq,y_eq,h_eq,u_one,w_one]
  cases i <;> simp [point,Z,H,sign]

theorem reads (f : Label n → Bool) : (frame n).Reads (point f) := by
  intro j hj i
  have anch : ∃ k, j = .inl k := by
    simp only [frame,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact ⟨_,rfl⟩
  obtain ⟨k,rfl⟩ := anch
  have z : Z f i ^ 2 = H i := by
    cases i with
    | inl k => simp [Z,H]
    | inr l => cases h : f (.inr l) <;> norm_num [Z,H,sign,h]
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [point,show Z f (.inl k) = 0 from rfl,frame,data,Fin.sum_univ_succ,z,add_assoc]

assert_kernel_only u_one
assert_kernel_only w_one
assert_kernel_only h_eq
assert_kernel_only pose_eq
assert_kernel_only reads

end TetraStereo.Combinatorics.UniversalStereo.Plane.NAE
