import TetraStereo.Combinatorics.UniversalOrbitHingePose
import TetraStereo.Combinatorics.UniversalPlaneGeometryBasis

/-!
# The frame parametrizes all labelled proper-motion classes exactly

Translation places O at zero. A proper rotation places OP and OQ
on the first and second axes. The positions of T and U are then
fixed by two inner products and two signed volumes, without making
any nonzero-height assumption on the individual sites.
-/
namespace TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
open HexagonStrip UniversalStereo
open scoped InnerProductSpace
noncomputable section

variable {x y z w : ℝ}

open HexagonCage

variable {p q : Fin 5 → V} {a b c d : ℝ}

private theorem valid_of_pose (h : Realizes constraints (pose x y z w)) :
    Valid x y z w := by
  obtain ⟨_,_,pt,tu,uq,_⟩ := (equations _).mp h
  simp [pose,normXYZ] at pt tu uq
  exact ⟨by linarith only [uq],by linarith only [pt],by linarith only [tu]⟩

private theorem normalize (h : Realizes constraints p)
    (o : p 0 = !₂[0,0,0]) (r : p 1 = !₂[1,0,0]) (s : p 4 = !₂[0,1,0]) :
    p = pose (p 3 0) (p 2 1) (p 2 2) (p 3 2) := by
  obtain ⟨_,_,_,_,_,_,_,t,u⟩ := (equations _).mp h
  simp [o,r,s,dotXYZ] at t u
  funext i
  fin_cases i
  · exact o
  · exact r
  · ext j
    fin_cases j
    · change p 2 0 = 1
      linarith only [t]
    · rfl
    rfl
  · ext j
    fin_cases j
    · rfl
    · change p 3 1 = 1
      linarith only [u]
    rfl
  exact s

theorem align (h : Realizes constraints p) :
    ∃ x y z w, Valid x y z w ∧ Proper p (pose x y z w) := by
  obtain ⟨_,op,_,_,_,oq,pq,_⟩ := (equations _).mp h
  obtain ⟨R,dr,r,s⟩ := Plane.Frame.align (U := 1) (W := 1) (s := 0)
    (b := p 1-p 0) (c := p 4-p 0)
    (by simpa using op) (by simpa using pq) (by simpa using oq)
  let q := fun i => R (p i-p 0)
  have m : Proper p q :=
    ⟨R,-R (p 0),dr,fun i => by simp [q,sub_eq_add_neg]⟩
  have g := (Plane.proper_realizes m constraints).mp h
  have atO : q 0 = !₂[0,0,0] := by ext j; fin_cases j <;> simp [q]
  have e := normalize g atO r (by simpa [q] using s)
  exact ⟨_,_,_,_,valid_of_pose (e ▸ g),e ▸ m⟩

private theorem dot_same (m : Proper p q) (i j : Fin 5) :
    ⟪p i-p 0,p j-p 0⟫_ℝ = ⟪q i-q 0,q j-q 0⟫_ℝ := by
  obtain ⟨R,t,_,e⟩ := m
  rw [← e,← e,← e,add_sub_add_right_eq_sub,add_sub_add_right_eq_sub,
    ← map_sub,← map_sub,R.inner_map_map]

theorem unique (m : Proper (pose x y z w) (pose a b c d)) :
    x = a ∧ y = b ∧ z = c ∧ w = d := by
  have vol := ((sameShape_iff 0 _ _).mpr m).2
  exact ⟨by simpa [pose,dotXYZ] using dot_same m 1 3,
    by simpa [pose,dotXYZ] using dot_same m 4 2,
    by simpa [pose,volumeAt,det] using vol 1 4 2,
    by simpa [pose,volumeAt,det] using vol 1 4 3⟩

theorem spatial (h : Realizes constraints p) :
    volumeAt 0 p 1 4 2 ≠ 0 ∨ volumeAt 0 p 1 4 3 ≠ 0 := by
  obtain ⟨x,y,z,w,g,m⟩ := align h
  have vol := ((sameShape_iff 0 _ _).mpr m).2
  rw [vol,vol]
  simpa [pose,volumeAt,det] using g.nonplanar

theorem chiral (h : Realizes constraints p) : ¬ Proper p (-p) := by
  intro m
  have zero (i : Fin 5) : volumeAt 0 p 1 4 i = 0 := by
    have e := ((sameShape_iff 0 _ _).mpr m).2 1 4 i
    rw [Atlas.volume_neg] at e
    linarith
  exact (spatial h).elim (fun a => a (zero 2)) (fun a => a (zero 3))

theorem neg_realizes (h : Realizes constraints p) : Realizes constraints (-p) := by
  rw [equations] at h ⊢
  simpa only [Function.Injective,Pi.neg_apply,neg_inj,← neg_sub',norm_neg,
    inner_neg_neg] using h

assert_kernel_only align
assert_kernel_only unique
assert_kernel_only spatial
assert_kernel_only chiral
assert_kernel_only neg_realizes
end
end TetraStereo.Combinatorics.Universal.Choice.Orbit.Hinge
