import TetraStereo.Combinatorics.HexagonStrip
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A stability obstruction for five unit directions in three dimensions

The five-difference energy controls all five allowed perturbations.
For each edge the coefficient of its error factors through two differences,
giving a relative bound even if the other four errors have arbitrary signs.
A nonzero sum of directions contributes five additional residuals.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Pentagon
open HexagonStrip
open scoped InnerProductSpace

private theorem dependence (a b c d e : V) :
    ∃ x y z w t : ℝ, x+y+z+w+t = 0 ∧
      x • a + y • b + z • c + w • d + t • e = 0 ∧ 0 < x^2+y^2+z^2+w^2+t^2 := by
  let f : Fin 4 → V := ![a-e,b-e,c-e,d-e]
  have dep : ¬ LinearIndependent ℝ f := by
    intro h
    have := h.fintype_card_le_finrank
    norm_num [V,finrank_euclideanSpace] at this
  obtain ⟨u,hu,k,hk⟩ := Fintype.not_linearIndependent_iff.mp dep
  refine ⟨u 0,u 1,u 2,u 3,-(u 0+u 1+u 2+u 3),by ring,?_,?_⟩
  · simp [f,Fin.sum_univ_succ] at hu
    convert hu using 1
    module
  · have h := sq_pos_of_ne_zero hk
    have s : 0 < ∑ j, u j ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨k,Finset.mem_univ _,h⟩
    apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
    simpa [Fin.sum_univ_succ,add_assoc] using s

private theorem cost (x y r k : ℝ) (h : |r| ≤ k) :
    -(k * (x^2+y^2)) ≤ 2*r*x*y := by
  have h1 := mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2) (sq_nonneg (x-y))
  have h2 := mul_nonneg (show 0 ≤ k+r by linarith only [(abs_le.mp h).1]) (sq_nonneg (x+y))
  linarith only [h1,h2]

/-- Bound the nominal cycle energy on the subspace of zero-sum coefficients. -/
private theorem coercive (x y z w t : ℝ) (sum : x+y+z+w+t = 0) :
    29/42 * (x^2+y^2+z^2+w^2+t^2) ≤
      ((x-y)^2+(y-z)^2+(z-w)^2+(w-t)^2+(t-x)^2)/2 := by
  have zz := congrArg (fun u : ℝ => u^2) sum
  dsimp only at zz
  linarith only [zz,sq_nonneg (5*x+3*z+3*w),sq_nonneg (5*y+3*w+3*t),
    sq_nonneg (5*z+3*t+3*x),sq_nonneg (5*w+3*x+3*y),sq_nonneg (5*t+3*y+3*z)]

noncomputable section
def err (a b : V) := ⟪a,b⟫_ℝ + 1/2

def residual (a b c d e : V) :=
  ⟪a,c⟫_ℝ + err a b + err b c - err d e

private def quad (x y z w t : ℝ) :=
  ((x-y)^2+(y-z)^2+(z-w)^2+(w-t)^2+(t-x)^2)/2

private theorem energy (a b c d e : V)
    (ha : ⟪a,a⟫_ℝ = 1) (hb : ⟪b,b⟫_ℝ = 1) (hc : ⟪c,c⟫_ℝ = 1)
    (hd : ⟪d,d⟫_ℝ = 1) (he : ⟪e,e⟫_ℝ = 1)
    (x y z w t : ℝ) (rel : x • a + y • b + z • c + w • d + t • e = 0) :
    quad x y z w t +
    (2*err a b*(x-t)*(y-z) + 2*err b c*(y-x)*(z-w) + 2*err c d*(z-y)*(w-t)
      + 2*err d e*(w-z)*(t-x) + 2*err e a*(t-w)*(x-y)) +
    (2*residual a b c d e*x*z + 2*residual b c d e a*y*w + 2*residual c d e a b*z*t
      + 2*residual d e a b c*w*x + 2*residual e a b c d*t*y) = 0 := by
  have h := congrArg (fun v : V => ⟪v,v⟫_ℝ) rel
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,inner_zero_right,
    ha,hb,hc,hd,he] at h
  unfold quad residual err
  simp only [real_inner_comm a b,real_inner_comm a c,real_inner_comm a d,real_inner_comm a e,
    real_inner_comm b c,real_inner_comm b d,real_inner_comm b e,real_inner_comm c d,
    real_inner_comm c e,real_inner_comm d e] at h ⊢
  convert h using 1
  ring

private theorem residual_bound (a b c d e : V)
    (ha : ⟪a,a⟫_ℝ = 1) (hb : ⟪b,b⟫_ℝ = 1) (hc : ⟪c,c⟫_ℝ = 1)
    (hd : ⟪d,d⟫_ℝ = 1) (he : ⟪e,e⟫_ℝ = 1) :
    |residual a b c d e| ≤ 5/2 * ‖a+b+c+d+e‖ := by
  have id : 2 * residual a b c d e = ⟪a+b+c+d+e,a+b+c-d-e⟫_ℝ := by
    simp only [residual,err,inner_add_left,inner_add_right,inner_sub_right,ha,hb,hc,hd,he,
      real_inner_comm a b,real_inner_comm a c,real_inner_comm a d,real_inner_comm a e,
      real_inner_comm b c,real_inner_comm b d,real_inner_comm b e,real_inner_comm c d,
      real_inner_comm c e,real_inner_comm d e]
    ring
  have one (v : V) (h : ⟪v,v⟫_ℝ = 1) : ‖v‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at h
    nlinarith [norm_nonneg v]
  have h : ‖a+b+c-d-e‖ ≤ 5 := by
    linarith only [norm_sub_le (a+b+c-d) e,norm_sub_le (a+b+c) d,norm_add_le (a+b) c,
      norm_add_le a b,one a ha,one b hb,one c hc,one d hd,one e he]
  have u := (abs_real_inner_le_norm (a+b+c+d+e) (a+b+c-d-e)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [← id,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at u
  linarith only [u]

private theorem budget {k l : ℝ} (x y z w t : ℝ)
    (s : x+y+z+w+t = 0) (p : 0 < x^2+y^2+z^2+w^2+t^2)
    (A B C D E F G H I J : ℝ)
    (hA : |A| ≤ k) (hB : |B| ≤ k) (hC : |C| ≤ k) (hD : |D| ≤ k) (hE : |E| ≤ k)
    (hF : |F| ≤ l) (hG : |G| ≤ l) (hH : |H| ≤ l) (hI : |I| ≤ l) (hJ : |J| ≤ l)
    (eq : quad x y z w t +
      (2*A*(x-t)*(y-z) + 2*B*(y-x)*(z-w) + 2*C*(z-y)*(w-t)
        + 2*D*(w-z)*(t-x) + 2*E*(t-w)*(x-y)) +
      (2*F*x*z + 2*G*y*w + 2*H*z*t + 2*I*w*x + 2*J*t*y) = 0) :
    29 ≤ 116*k + 84*l := by
  have near : (1-4*k) * quad x y z w t ≤ 2*l*(x^2+y^2+z^2+w^2+t^2) := by
    unfold quad at eq ⊢
    linarith only [eq,cost (x-t) (y-z) A k hA,cost (y-x) (z-w) B k hB,
      cost (z-y) (w-t) C k hC,cost (w-z) (t-x) D k hD,cost (t-w) (x-y) E k hE,
      cost x z F l hF,cost y w G l hG,cost z t H l hH,cost w x I l hI,cost t y J l hJ]
  by_cases small : 0 ≤ 1-4*k
  · have c := mul_le_mul_of_nonneg_left (coercive x y z w t s) small
    apply le_of_mul_le_mul_right _ p
    unfold quad at near
    linarith only [c,near]
  linarith only [small,(abs_nonneg F).trans hF]

/-- Explicit obstruction with independent adjacent Gram errors and a
closure residual. When the vectors sum to zero this forces k ≥ 1/4.
When all adjacent entries equal −1/2 it forces norm of the sum ≥ 29/210. -/
theorem obstruction (a b c d e : V)
    (ha : ⟪a,a⟫_ℝ = 1) (hb : ⟪b,b⟫_ℝ = 1) (hc : ⟪c,c⟫_ℝ = 1)
    (hd : ⟪d,d⟫_ℝ = 1) (he : ⟪e,e⟫_ℝ = 1)
    {k : ℝ} (ab : |err a b| ≤ k) (bc : |err b c| ≤ k) (cd : |err c d| ≤ k)
    (de : |err d e| ≤ k) (ea : |err e a| ≤ k) :
    29 ≤ 116*k + 210*‖a+b+c+d+e‖ := by
  obtain ⟨x,y,z,w,t,s,r,p⟩ := dependence a b c d e
  have bound (u v w' y' z' : V)
      (u1 : ⟪u,u⟫_ℝ = 1) (v1 : ⟪v,v⟫_ℝ = 1) (w1 : ⟪w',w'⟫_ℝ = 1)
      (y1 : ⟪y',y'⟫_ℝ = 1) (z1 : ⟪z',z'⟫_ℝ = 1)
      (eq : u+v+w'+y'+z' = a+b+c+d+e) :
      |residual u v w' y' z'| ≤ 5/2 * ‖a+b+c+d+e‖ := by
    rw [← eq]
    exact residual_bound u v w' y' z' u1 v1 w1 y1 z1
  have bnd := budget x y z w t s p _ _ _ _ _ _ _ _ _ _ ab bc cd de ea
    (bound a b c d e ha hb hc hd he rfl) (bound b c d e a hb hc hd he ha (by abel))
    (bound c d e a b hc hd he ha hb (by abel)) (bound d e a b c hd he ha hb hc (by abel))
    (bound e a b c d he ha hb hc hd (by abel))
    (energy a b c d e ha hb hc hd he x y z w t r)
  linarith only [bnd]

assert_kernel_only obstruction
end
end TetraStereo.Combinatorics.UniversalStereo.MolIdeal.Pentagon
