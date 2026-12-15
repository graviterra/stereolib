import TetraStereo.Combinatorics.UniversalAtlasCheck

/-!
# A missing distance in a rectangular block

The four row sites and the four column sites may be disjoint. The
determinant of the mixed Gram matrix is the product of the two signed
volumes. The other 24 entries of a five-by-five rectangle determine
the missing corner whenever this product is nonzero.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path
open HexagonStrip
open scoped InnerProductSpace

structure Four (I : Type) where
  a : I
  b : I
  c : I
  d : I
  deriving Repr, DecidableEq

variable {I : Type} (L R : Four I)

def Four.sites (u : Four I) := [u.a,u.b,u.c,u.d]

noncomputable def Four.vol (u : Four I) (p : I → V) :=
  det (p u.b-p u.a) (p u.c-p u.a) (p u.d-p u.a)

def Block (A : I → I → Prop) (x y : I) :=
  (∀ i ∈ L.sites, ∀ j ∈ R.sites, A i j) ∧
  (∀ j ∈ R.sites, A x j) ∧ (∀ i ∈ L.sites, A i y)

section Arithmetic
variable {K : Type} [Field K] (D : I → I → K)

def scalar (a b u v : I) := (D u b + D a v - D a b - D u v) / 2

def mixed :=
  let g := scalar D L.a R.a
  g L.b R.b * (g L.c R.c * g L.d R.d - g L.c R.d * g L.d R.c) -
  g L.b R.c * (g L.c R.b * g L.d R.d - g L.c R.d * g L.d R.b) +
  g L.b R.d * (g L.c R.b * g L.d R.c - g L.c R.c * g L.d R.b)

def corner (x y : I) :=
  let g := fun i => scalar D L.a R.a i y
  let w := mixed {L with b := x} R D * g L.b +
    mixed {L with c := x} R D * g L.c + mixed {L with d := x} R D * g L.d
  D x R.a + D L.a y - D L.a R.a - 2 * (w / mixed L R D)

end Arithmetic

-- In a rectangular table the two arguments of a distance cannot be swapped.
private theorem expand (u v w z t : V) :
    det z v w * ⟪u,t⟫_ℝ + det u z w * ⟪v,t⟫_ℝ + det u v z * ⟪w,t⟫_ℝ =
      det u v w * ⟪z,t⟫_ℝ := by
  simp [det,PiLp.inner_apply,Fin.sum_univ_succ]
  ring

variable {p : I → V} {D : I → I → ℝ}

def Exact (p : I → V) (D : I → I → ℝ) (i j : I) := D i j = ‖p i-p j‖^2

theorem scalar_exact {a b u v : I}
    (ub : Exact p D u b) (av : Exact p D a v)
    (ab : Exact p D a b) (uv : Exact p D u v) :
    scalar D a b u v = ⟪p u-p a,p v-p b⟫_ℝ := by
  unfold Exact at ub av ab uv
  rw [scalar,ub,av,ab,uv]
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

theorem mixed_exact (h : ∀ i ∈ L.sites, ∀ j ∈ R.sites, Exact p D i j) :
    mixed L R D = L.vol p * R.vol p := by
  have g (i) (hi : i ∈ L.sites) (j) (hj : j ∈ R.sites) :=
    scalar_exact (h i hi R.a List.mem_cons_self) (h L.a List.mem_cons_self j hj)
      (h L.a List.mem_cons_self R.a List.mem_cons_self) (h i hi j hj)
  have b : L.b ∈ L.sites := by simp [Four.sites]
  have c : L.c ∈ L.sites := by simp [Four.sites]
  have d : L.d ∈ L.sites := by simp [Four.sites]
  have u : R.b ∈ R.sites := by simp [Four.sites]
  have v : R.c ∈ R.sites := by simp [Four.sites]
  have w : R.d ∈ R.sites := by simp [Four.sites]
  simp only [mixed,g _ b _ u,g _ b _ v,g _ b _ w,g _ c _ u,g _ c _ v,g _ c _ w,
    g _ d _ u,g _ d _ v,g _ d _ w,Four.vol,HexagonOrbit.mixed_gram]

private theorem divide_out (u v w z t : V) (r : ℝ) (nz : det u v w * r ≠ 0) :
    (det z v w * r * ⟪u,t⟫_ℝ + det u z w * r * ⟪v,t⟫_ℝ +
      det u v z * r * ⟪w,t⟫_ℝ) / (det u v w * r) = ⟪z,t⟫_ℝ := by
  rw [div_eq_iff nz]
  linear_combination r * expand u v w z t

theorem corner_exact {x y : I} (h : Block L R (Exact p D) x y)
    (nz : mixed L R D ≠ 0) :
    corner L R D x y = ‖p x-p y‖^2 := by
  obtain ⟨base,hx,hy⟩ := h
  have ha : L.a ∈ L.sites := List.mem_cons_self
  have hb : L.b ∈ L.sites := by simp [Four.sites]
  have hc : L.c ∈ L.sites := by simp [Four.sites]
  have hd : L.d ∈ L.sites := by simp [Four.sites]
  have ha' : R.a ∈ R.sites := List.mem_cons_self
  have g (i) (hi : i ∈ L.sites) :=
    scalar_exact (base i hi _ ha') (hy _ ha) (base _ ha _ ha') (hy _ hi)
  have b := mixed_exact {L with b := x} R (D := D) (p := p) (by
    intro i hi
    simp only [Four.sites,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact base _ ha
    · exact hx
    · exact base _ hc
    · exact base _ hd)
  have c := mixed_exact {L with c := x} R (D := D) (p := p) (by
    intro i hi
    simp only [Four.sites,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact base _ ha
    · exact base _ hb
    · exact hx
    · exact base _ hd)
  have d := mixed_exact {L with d := x} R (D := D) (p := p) (by
    intro i hi
    simp only [Four.sites,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact base _ ha
    · exact base _ hb
    · exact base _ hc
    · exact hx)
  rw [mixed_exact _ _ base] at nz
  have cancel := divide_out (p L.b-p L.a) (p L.c-p L.a) (p L.d-p L.a)
    (p x-p L.a) (p y-p R.a) (R.vol p) nz
  simp only [corner,b,c,d,mixed_exact L R base,g _ hb,g _ hc,g _ hd]
  rw [show D x R.a = _ from hx _ ha',show D L.a y = _ from hy _ ha,
    show D L.a R.a = _ from base _ ha _ ha']
  simp only [Four.vol] at cancel ⊢
  rw [cancel]
  simp only [norm_sub_sq_real,inner_sub_left,inner_sub_right]
  ring

assert_kernel_only mixed_exact
assert_kernel_only corner_exact
end TetraStereo.Combinatorics.UniversalStereo.Path
