import TetraStereo.Combinatorics.FourLawSZOrbitRowsLaw

/-! Derive the symmetries of the coefficients from those of the columns. -/
namespace TetraStereo.Four.Rotate
noncomputable section
variable {G F K : Type*} [Group G] [HasDistribNeg G] [Field F] [Field K]
variable {D J U V : G → G → F} {a b e f : G → F} {h : G}
variable {ι : F →+* K} {σ : K ≃+* K}

omit [Group G] [HasDistribNeg G] in
theorem affine_unique {d u : G → F} (r : G) (live : d r ≠ 0)
    (indep : ¬ ∃ c, ∀ y, u y = c * d y)
    {i : F →+* K} {A B C E : K}
    (eq : ∀ y, A * i (u y) + B * i (d y) = C * i (u y) + E * i (d y)) :
    A = C ∧ B = E := by
  have eqA : A = C := by
    by_contra ne
    apply indep
    refine ⟨u r / d r,?_⟩
    intro y
    rw [div_mul_eq_mul_div,eq_div_iff live]
    apply i.injective
    rw [map_mul,map_mul]
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    linear_combination i (d r) * eq y - i (d y) * eq r
  refine ⟨eqA,?_⟩
  have nz : i (d r) ≠ 0 := fun z => live (i.injective (z.trans (map_zero i).symm))
  have q := eq r
  rw [eqA] at q
  exact mul_right_cancel₀ nz (add_left_cancel q)

theorem Rows.equivariance (t : Rows h D J U V a b e f)
    (indep : ∀ x, ¬ ∃ c, ∀ y, U x y = c * D x y)
    (odd : ∀ x y, U (-x) (-y) = -U x y)
    (even : ∀ x y, D (-x) (-y) = D x y)
    (galU : ∀ x y, ι (U (h*x) (h*y)) = σ (ι (U x y)))
    (galD : ∀ x y, ι (D (h*x) (h*y)) = σ (ι (D x y))) :
    Equivariance h a b ι σ := by
  have parity (x : G) : a (-x) = a x ∧ b (-x) = -b x := by
    obtain ⟨r,nz⟩ := t.liveD x
    suffices a (-x) = a x ∧ -b (-x) = b x from ⟨this.1,neg_eq_iff_eq_neg.mp this.2⟩
    apply affine_unique (i := RingHom.id F) r nz (indep x)
    intro y
    simp only [RingHom.id_apply]
    have q := t.lawU (-x) (-y)
    rw [mul_neg,mul_neg,odd,t.lawU,odd,even] at q
    linear_combination q
  have gal (x : G) : ι (a (h*x)) = σ (ι (a x)) ∧ ι (b (h*x)) = σ (ι (b x)) := by
    obtain ⟨r,nz⟩ := t.liveD (h*x)
    apply affine_unique (i := ι) r nz (indep (h*x))
    intro y
    obtain ⟨w,rfl⟩ : ∃ w, y = h*w := ⟨h⁻¹*y,by simp⟩
    have q := galU (h*x) (h*w)
    rw [t.lawU (h*x) (h*w)] at q
    have rhs : σ (ι (U (h*x) (h*w))) = σ (ι (a x * U x w + b x * D x w)) := congrArg (fun t => σ (ι t)) (t.lawU x w)
    rw [rhs] at q
    simp only [map_add,map_mul] at q
    rw [galU,galD]
    rw [galU,galD] at q
    exact q
  exact ⟨fun x => (parity x).1,fun x => (parity x).2,fun x => (gal x).1,fun x => (gal x).2⟩

assert_kernel_only affine_unique
assert_kernel_only Rows.equivariance
#print axioms Rows.equivariance
end
end TetraStereo.Four.Rotate
