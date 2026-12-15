import TetraStereo.Combinatorics.UniversalOrbitHingeFourCheck
import TetraStereo.Combinatorics.UniversalOrbitGeometrySign

/-!
# Polynomial signs for a marked four-ring

Volume changes sign under the permitted transposition. So does
each paired squared-length difference. The product of either
difference with volume is therefore a marked pseudoscalar. Volume
alone also works on domains with no admissible chiral exchange.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

open HexagonCage

variable {p q : Fin 4 → V} {a b : ℝ}

open Mirror
variable {e : Width} {ρ σ : Config}

def vol (ρ : Config) := volumeAt 1 (decode ρ) 0 2 3

def product (i : Fin 4) (ρ : Config) := vol ρ * defect (decode ρ) i

theorem vol_ne (c : Chiral mark ρ) : vol ρ ≠ 0 := by
  intro f
  exact c (proper_orbit (flat_four f))

theorem continuous_site (i : Fin 4) : Continuous (fun ρ : Config => decode ρ i) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
    (continuous_pi fun j => continuous_apply (i,j))

theorem continuous_vol : Continuous vol := by
  have h := continuous_pi continuous_site
  change Continuous (fun ρ : Config => volumeAt 1 (decode ρ) 0 2 3)
  unfold volumeAt det
  fun_prop

theorem room_neg (h : ρ ∈ room e) : -ρ ∈ room e := by
  rw [in_room] at h ⊢
  change Function.Injective (-decode ρ) ∧ |‖(-decode ρ) 0-(-decode ρ) 1‖-1| ≤ _ ∧
    |‖(-decode ρ) 2-(-decode ρ) 1‖-1| ≤ _ ∧ |‖(-decode ρ) 0-(-decode ρ) 3‖-1| ≤ _ ∧
    |‖(-decode ρ) 2-(-decode ρ) 3‖-1| ≤ _
  simpa only [Function.Injective,Pi.neg_apply,neg_inj,← neg_sub',norm_neg] using h

theorem locus_neg (h : ρ ∈ locus mark (room e)) : -ρ ∈ locus mark (room e) := by
  refine ⟨room_neg h.1,?_⟩
  intro eq
  rw [neg_neg] at eq
  exact h.2 eq.symm

theorem vol_neg (ρ : Config) : vol (-ρ) = -vol ρ := Atlas.volume_neg 1 (decode ρ) 0 2 3

theorem product_neg (i : Fin 4) (ρ : Config) : product i (-ρ) = -product i ρ := by
  rw [product,vol_neg]
  change -vol ρ * defect (-decode ρ) i = -product i ρ
  simp only [defect,Atlas.neg_distance,product,neg_mul]

theorem product_pseudoscalar (e : Width) {i : Fin 4} (fix : swap i = i) :
    Pseudoscalar mark (locus mark (room e)) (product i) := by
  have inv (x y : Config) (eq : orbit mark false x = orbit mark false y) :
      product i y = product i x := by
    obtain ⟨π,h,m⟩ := orbit_proper_iff.mp eq
    obtain ⟨dist,v⟩ := (sameShape_iff 1 _ _).mpr m
    have volEq := v 0 2 3
    rcases allowed h with rfl|rfl
    · simp only [product,vol,defect,dist,volEq,Function.comp_apply,Equiv.refl_apply]
      rfl
    rw [volume_swap] at volEq
    simp only [product,vol,defect,dist,volEq,Function.comp_apply,swap_zero,swap_two,fix]
    ring
  refine ⟨?_,fun x _ y _ => inv x y,fun x _ y _ eq => (inv _ _ eq.symm).trans (product_neg _ _)⟩
  exact (continuous_vol.mul ((((continuous_site 0).sub (continuous_site i)).norm.pow 2).sub
    (((continuous_site 2).sub (continuous_site i)).norm.pow 2))).continuousOn

private theorem equal_pinned {r : ℚ} (n : ¬ 0 < r) {x y : ℝ}
    (a : |x-1| ≤ r) (b : |y-1| ≤ r) : x = y := by
  have h : (r:ℝ) ≤ 0 := by exact_mod_cast le_of_not_gt n
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp (a.trans h))).trans
    (sub_eq_zero.mp (abs_nonpos_iff.mp (b.trans h))).symm

private theorem pair_free {r s : ℚ} {i : Fin 4} (fix : swap i = i)
    (m : Proper (decode ρ) (decode σ ∘ swap)) (n : defect (decode ρ) i ≠ 0)
    (a : |‖decode ρ 0-decode ρ i‖-1| ≤ r) (b : |‖decode ρ 2-decode ρ i‖-1| ≤ s)
    (g : |‖decode σ 0-decode σ i‖-1| ≤ r) (k : |‖decode σ 2-decode σ i‖-1| ≤ s) :
    0 < r ∧ 0 < s := by
  have d := ((sameShape_iff 1 _ _).mpr m).1
  have f := d 0 i
  have l := d 2 i
  simp only [Function.comp_apply,fix,swap_zero,swap_two] at f l
  constructor
  · by_contra z
    exact n (by rw [defect,l,equal_pinned z a g,sub_self])
  by_contra z
  exact n (by rw [defect,f,equal_pinned z b k,sub_self])

theorem volume_pseudoscalar (ab : ¬ (0 < e.a ∧ 0 < e.b)) (cd : ¬ (0 < e.c ∧ 0 < e.d)) :
    Pseudoscalar mark (locus mark (room e)) vol := by
  have inv (x) (hx : x ∈ locus mark (room e)) (y) (hy : y ∈ locus mark (room e))
      (eq : orbit mark false x = orbit mark false y) : vol y = vol x := by
    obtain ⟨π,h,m⟩ := orbit_proper_iff.mp eq
    rcases allowed h with rfl|rfl
    · exact (((sameShape_iff 1 _ _).mpr m).2 0 2 3).symm
    obtain ⟨_,a,b,c,d⟩ := in_room.mp hx.1
    obtain ⟨_,f,g,j,k⟩ := in_room.mp hy.1
    rcases nonzero hx.2 with n|n
    · exact (ab (pair_free swap_one m n a b f g)).elim
    exact (cd (pair_free swap_three m n c d j k)).elim
  exact ⟨continuous_vol.continuousOn,inv,
    fun x hx y hy eq => (inv _ (locus_neg hx) y hy eq.symm).trans (vol_neg _)⟩

assert_kernel_only vol_ne
assert_kernel_only continuous_vol
assert_kernel_only room_neg
assert_kernel_only locus_neg
assert_kernel_only vol_neg
assert_kernel_only product_neg
assert_kernel_only product_pseudoscalar
assert_kernel_only volume_pseudoscalar
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge.Four
