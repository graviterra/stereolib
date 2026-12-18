import TetraStereo.Combinatorics.UniversalMolResonancePhaseCusp
import TetraStereo.Combinatorics.UniversalMolResonancePhaseVariational

/-!
# Exact ground multiplicities on the zero-field phase boundary

Away from the turning point there are four independent real ground
states. At the turning point the scalar and cubic singlets coexist
with the three magnetic copies of the lowest triplet, giving five.
We count the dimension of the full eigenspace, including every
superposition, by restricting to one coordinate per occupied copy.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
noncomputable section

set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

/-- Full eigenspace of the zero-field Hamiltonian in product coordinates. -/
def space (x y z E : ℝ) : Submodule ℝ (Config → ℝ) :=
  LinearMap.ker ((Matrix.of (entry x y z 0)).mulVecLin - E • LinearMap.id)

theorem mem_space (x y z E : ℝ) (v : Config → ℝ) :
    v ∈ space x y z E ↔ actionR x y z 0 v = E • v := by
  rw [space,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero]
  have entry_eq : (Matrix.of (entry x y z 0)).mulVecLin v = actionR x y z 0 v :=
    funext (entry_action x y z 0 v)
  rw [entry_eq]
  rfl

/-- The scalar singlet is block 0, the cubic singlet block 2, and the
quartic triplet block 7. The two singlet tests overlap at zero. -/
def occupied (e : ℝ) (k : Block) : Prop :=
  k = 0 ∧ e ≤ 0 ∨ k = 2 ∧ 0 ≤ e ∨ k = 7

instance (e : ℝ) (k : Block) : Decidable (occupied e k) := by
  unfold occupied
  infer_instance

private theorem one (M : Matrix (Fin 1) (Fin 1) ℝ) (E : ℝ) :
    Mode M E ↔ E = M 0 0 := by
  rw [mode_iff_det,Matrix.det_fin_one]
  simp [sub_eq_zero]
  exact eq_comm

/-- All modes at the tie energy, including both singlets when ell vanishes. -/
theorem tie_modes (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (q : probe x y z = 0) (k : Block) :
    Mode (matrices x y z k) (A x y z - max 0 (ell x y z)) ↔ occupied (ell x y z) k := by
  have hx := hz.trans h
  have hs := le_max_left (0 : ℝ) (ell x y z)
  have hd : d x z ≠ 0 := (mul_pos hz (sub_pos.mpr h)).ne'
  by_cases k0 : k = 0
  · subst k
    rw [one]
    have eq : matrices x y z 0 (0 : Fin 1) (0 : Fin 1) = A x y z := by norm_num [matrices,cx,cy,cz,A]; ring
    rw [eq,sub_eq_self]
    simp [occupied]
  by_cases k2 : k = 2
  · subst k
    change Mode (n := 3) _ _ ↔ _
    rw [mode_iff_det]
    change shiftedDet (n := 3) (matrices x y z 2) (A x y z - max 0 (ell x y z)) = 0 ↔ _
    rw [det_P]
    have hp := common_root x y z (max 0 (ell x y z)) hd
    unfold probe at q
    simp only [q,and_true] at hp
    simp only [hp,max_eq_right_iff]
    have aux (he : 0 ≤ ell x y z) : D x y z = 0 := by
      rw [max_eq_right he] at q
      exact (curve_sign x y z hz h (by unfold ell at he; linarith)).2.1.mp q
    simp [occupied,show (2 : Block) ≠ 0 by decide,show (2 : Block) ≠ 7 by decide]
    exact aux
  by_cases k7 : k = 7
  · subst k
    change Mode (n := 4) _ _ ↔ _
    rw [mode_iff_det]
    change shiftedDet (n := 4) (matrices x y z 7) (A x y z - max 0 (ell x y z)) = 0 ↔ _
    rw [det_Q]
    exact iff_of_true q (.inr (.inr rfl))
  have no : ¬ occupied (ell x y z) k := by simp [occupied,k0,k2,k7]
  apply iff_of_false _ no
  intro m
  by_cases k6 : k = 6
  · subst k
    change Mode (n := 2) _ _ at m
    rw [mode_iff_det,Matrix.det_fin_two] at m
    norm_num [A,matrices,cx,cy,cz,Matrix.one_apply] at m
    linarith only [m,sq_nonneg (max 0 (ell x y z)),mul_nonneg hs hx.le,mul_nonneg hs hz.le,
      mul_nonneg hx.le hz.le,sq_pos_of_pos hz]
  fin_cases k <;> first | contradiction | (rw [one] at m; norm_num [matrices,cx,cy,cz,A] at m; linarith)

private def slot (k : Block) : Fin (dim k) :=
  ⟨if k = 2 then 1 else if k = 7 then 2 else 0, by fin_cases k <;> decide⟩

private def Solves {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (E : ℝ) (v : Fin n → ℝ) : Prop :=
  ∀ i, (∑ j, M i j * v j) = E * v i

private theorem simple2 (x y z s : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (v : Fin 3 → ℝ)
    (eq : Solves (n := 3) (matrices x y z 2) (A x y z - s) v) (zero : v 1 = 0) : v = 0 := by
  have e0 := eq 0
  have e1 := eq 1
  norm_num [matrices,cx,cy,cz,A,Fin.sum_univ_succ,zero] at e0 e1
  have v0 : v 0 = 0 := by
    have p : 0 < 2*x+y-2*z+s := by linarith
    apply (mul_eq_zero.mp _).resolve_left p.ne'
    linear_combination e0 - 2*e1
  have v2 : v 2 = 0 := by
    apply (mul_eq_zero.mp _).resolve_left hz.ne'
    rw [v0] at e1
    linear_combination 6*e1
  funext i
  fin_cases i <;> first | exact v0 | exact zero | exact v2

private theorem simple7 (x y z s : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (hs : 0 ≤ s) (he : ell x y z ≤ s) (v : Fin 4 → ℝ)
    (eq : Solves (n := 4) (matrices x y z 7) (A x y z - s) v) (zero : v 2 = 0) : v = 0 := by
  have e0 := eq 0
  have e1 := eq 1
  have e3 := eq 3
  norm_num [matrices,cx,cy,cz,A,Fin.sum_univ_succ,zero] at e0 e1
  simp only [Fin.sum_univ_succ] at e3
  change (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((90 : ℤ) : ℝ)) / 36 * v 0 + (
    (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((144 : ℤ) : ℝ)) / 36 * v 1 + (
    (x * ((0 : ℤ) : ℝ) + y * ((0 : ℤ) : ℝ) + z * ((-18 : ℤ) : ℝ)) / 36 * v 2 + (
    (x * ((0 : ℤ) : ℝ) + y * ((-54 : ℤ) : ℝ) + z * ((0 : ℤ) : ℝ)) / 36 * v 3 + 0))) =
      (A x y z - s) * v 3 at e3
  norm_num [A,zero] at e3
  rw [show (3 : Fin 4) = Fin.succ 2 by rfl] at e3
  let p := 90*x + 45*y - 40*z + 45*s
  let q := 36*x + 72*y - 4*z + 72*s
  let g := 2*x - 2*y + z + 2*s
  have hp : 0 < p := by unfold p; linarith
  have hq : 0 < q := by unfold q; linarith
  have hg : 0 < g := by unfold g; unfold ell at he; linarith
  have sum : p*v 0^2 + q*v 1^2 + g*v 3^2 +
      25*z*(v 0+v 3/5)^2 + 64*z*(v 1+v 3/8)^2 = 0 := by
    unfold p q g
    rw [show (3 : Fin 4) = Fin.succ 2 by rfl]
    linear_combination 45*v 0*e0 + 72*v 1*e1 + 2*v (Fin.succ 2)*e3
  by_contra ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  change v i ≠ 0 at hi
  have pos : 0 < p*v 0^2 + q*v 1^2 + g*v 3^2 +
      25*z*(v 0+v 3/5)^2 + 64*z*(v 1+v 3/8)^2 := by
    fin_cases i <;> first | exact False.elim (hi zero) | positivity
  exact pos.ne' sum

private theorem simple (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (q : probe x y z = 0) (k : Block) (v : Fin (dim k) → ℝ)
    (eq : Solves (matrices x y z k) (A x y z - max 0 (ell x y z)) v)
    (zero : v (slot k) = 0) : v = 0 := by
  by_contra nv
  have active := (tie_modes x y z hz h hy q k).mp ⟨v,nv,eq⟩
  rcases active with ⟨rfl,_⟩ | ⟨rfl,_⟩ | rfl
  · apply nv
    funext i
    have hi : i = slot 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [hi]
    exact zero
  · exact nv (simple2 x y z _ hz h hy (le_max_left _ _) v eq zero)
  · exact nv (simple7 x y z _ hz h hy (le_max_left _ _) (le_max_right _ _) v eq zero)

private theorem extend (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (q : probe x y z = 0) (k : Block) (t : ℝ)
    (off : ¬ occupied (ell x y z) k → t = 0) :
    ∃ v, Solves (matrices x y z k) (A x y z - max 0 (ell x y z)) v ∧ v (slot k) = t := by
  by_cases ok : occupied (ell x y z) k
  · obtain ⟨u,nu,ev⟩ := (tie_modes x y z hz h hy q k).mpr ok
    have nz : u (slot k) ≠ 0 := fun z => nu (simple _ _ _ hz h hy q k u ev z)
    refine ⟨fun i => t / u (slot k) * u i,?_,div_mul_cancel₀ t nz⟩
    intro i
    rw [← mul_assoc, mul_comm (A x y z - max 0 (ell x y z)),mul_assoc,← ev]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  exact ⟨0,by intro i; simp, (off ok).symm⟩

private def assembly : (Idx → ℝ) ≃ₗ[ℝ] (Config → ℝ) :=
  let L : (Idx → ℝ) →ₗ[ℝ] (Config → ℝ) :=
    { toFun := synth vec
      map_add' := by
        intro c d
        funext s
        simp [synth,add_mul,Finset.sum_add_distrib]
      map_smul' := by
        intro t c
        funext s
        simp [synth,mul_assoc,Finset.mul_sum] }
  LinearEquiv.ofBijective L basis

private theorem assembly_mem (x y z E : ℝ) (c : Idx → ℝ) :
    assembly c ∈ space x y z E ↔
      ∀ p : Copy, Solves (matrices x y z p.1) E (fun j => c ⟨p,j⟩) := by
  rw [mem_space,← map_smul]
  have eq : actionR x y z 0 (assembly c) = assembly (inBlocks (matrices x y z) 0 c) :=
    action_change x y z 0 c
  rw [eq,assembly.injective.eq_iff,funext_iff]
  simp only [inBlocks,zero_mul,sub_zero,Pi.smul_apply,smul_eq_mul]
  exact ⟨fun h p j => h ⟨p,j⟩, fun h i => h i.1 i.2⟩

abbrev Active (e : ℝ) := {p : Copy // occupied e p.1}

private def restrict (x y z E : ℝ) : space x y z E →ₗ[ℝ] (Active (ell x y z) → ℝ) where
  toFun v p := assembly.symm v.val ⟨p.val,slot p.val.1⟩
  map_add' := by intro u v; funext p; simp
  map_smul' := by intro t v; funext p; simp

private theorem bijective (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (q : probe x y z = 0) :
    Function.Bijective (restrict x y z (A x y z - max 0 (ell x y z))) := by
  let E := A x y z - max 0 (ell x y z)
  constructor
  · apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have eq := (assembly_mem x y z E (assembly.symm v.val)).mp
      (by rw [assembly.apply_symm_apply]; exact v.property)
    apply Subtype.ext
    apply assembly.symm.injective
    change assembly.symm v.val = assembly.symm 0
    rw [map_zero]
    funext i
    let u := fun j => assembly.symm v.val ⟨i.1,j⟩
    by_cases ok : occupied (ell x y z) i.1.1
    · have zero : u (slot i.1.1) = 0 := congrFun hv ⟨i.1,ok⟩
      exact congrFun (simple x y z hz h hy q _ u (eq i.1) zero) i.2
    have off : u = 0 := by
      by_contra nu
      exact ok ((tie_modes x y z hz h hy q _).mp ⟨u,nu,eq i.1⟩)
    exact congrFun off i.2
  · intro f
    let g := fun p : Copy => if ok : occupied (ell x y z) p.1 then f ⟨p,ok⟩ else 0
    choose u sol coord using fun p : Copy =>
      extend x y z hz h hy q p.1 (g p) (fun hn => by simp [g,hn])
    let c : Idx → ℝ := fun i => u i.1 i.2
    have mem := (assembly_mem x y z E c).mpr sol
    refine ⟨⟨assembly c,mem⟩,?_⟩
    funext p
    change assembly.symm (assembly c) ⟨p.val,slot p.val.1⟩ = f p
    rw [assembly.symm_apply_apply]
    exact (coord p.val).trans (by simp [g,p.property])

private theorem active_count (e : ℝ) : Fintype.card (Active e) = if e = 0 then 5 else 4 := by
  unfold Active
  rw [Fintype.card_subtype]
  rcases lt_trichotomy e 0 with neg|eq|pos
  · simp only [occupied,neg.le,not_le.mpr neg,neg.ne,and_true,and_false,false_or,if_false]
    decide +kernel
  · subst e
    simp only [occupied,le_rfl,and_true,if_true]
    decide +kernel
  · simp only [occupied,pos.le,not_le.mpr pos,pos.ne',and_true,and_false,false_or,if_false]
    decide +kernel

/-- Each occupied magnetic copy contributes one independent coordinate.
The count applies to the actual real product-basis eigenspace. -/
theorem tie_dimension (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (q : probe x y z = 0) :
    Module.finrank ℝ (space x y z (A x y z - max 0 (ell x y z))) =
      if ell x y z = 0 then 5 else 4 := by
  let e := LinearEquiv.ofBijective _ (bijective x y z hz h hy q)
  rw [e.finrank_eq,Module.finrank_pi,active_count]

theorem tie_ground (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (q : probe x y z = 0) :
    PhysicalGround x y z 0 0 0 (A x y z - max 0 (ell x y z)) ∧
    ∀ m : Fin 3, PhysicalGround x y z 0 1 ((m.val : ℝ) - 1) (A x y z - max 0 (ell x y z)) := by
  have zf := zero_field x y z (hz.trans h).le hy hz
  rw [test,if_neg (not_lt.mpr h.le),if_neg h.ne',q] at zf
  obtain ⟨low0,low1⟩ := coincident x y z hy hz h q
  have win0 := (diagram x y z 0 0).mp (zf.1.mpr le_rfl)
  have win1 := (diagram x y z 0 1).mp (zf.2.1.mpr le_rfl)
  constructor
  · rw [ground_levels,zero_mul,add_zero,low0,abs_zero,zero_mul]
    refine ⟨?_,win0,rfl,rfl⟩
    obtain ⟨k,hk,m⟩ := (bottom_isLeast (matrices x y z) 0).1
    refine ⟨⟨k,0⟩,hk,?_,?_⟩
    · simp [mag,hk]
    · rw [← low0]
      exact m
  · intro m
    rw [ground_levels,zero_mul,add_zero,low1,abs_zero,zero_mul]
    refine ⟨⟨⟨7,m⟩,rfl,?_,(tie_modes x y z hz h hy q 7).mpr (.inr (.inr rfl))⟩,win1,rfl,rfl⟩
    simp [mag,spin]

/-- The cusp is the unique point on this boundary with five ground
states in a basis. At all other ties there are four. -/
theorem boundary_multiplicity (x y z : ℝ) (hz : 0 < z) (h : z < x) (hy : 0 ≤ y)
    (q : probe x y z = 0) :
    Module.finrank ℝ (space x y z (A x y z - max 0 (ell x y z))) =
      if y = peak x ∧ z = turn x then 5 else 4 := by
  rw [tie_dimension x y z hz h hy q]
  have eq : ell x y z = 0 ↔ y = peak x ∧ z = turn x := by
    constructor
    · intro e
      have v : y = (x+5*z)/4 := by unfold ell at e; linarith
      have hd := v.ge
      rw [curve_probe x y z hd] at q
      have g := (curve_sign x y z hz h hd).2.1.mp q
      rw [v] at g
      have tx := (turn_bounds x (hz.trans h)).1
      have pos : 0 < 26*x+19*(turn x+z) := by linarith
      have ze : z = turn x := by
        apply sub_eq_zero.mp
        apply (mul_eq_zero.mp _).resolve_right pos.ne'
        linarith only [g,curve_vertex x z,turn_eq x]
      exact ⟨by rw [v,ze]; rfl,ze⟩
    · rintro ⟨rfl,rfl⟩
      unfold ell peak
      ring
  simp only [eq]

theorem apex_five (x : ℝ) (hx : 0 < x) :
    Module.finrank ℝ (space x (peak x) (turn x) (A x (peak x) (turn x))) = 5 ∧
    PhysicalGround x (peak x) (turn x) 0 0 0 (A x (peak x) (turn x)) ∧
    ∀ m : Fin 3, PhysicalGround x (peak x) (turn x) 0 1 ((m.val : ℝ) - 1)
      (A x (peak x) (turn x)) := by
  obtain ⟨tp,_,tx,px,_⟩ := turn_bounds x hx
  have h : turn x < x := by linarith
  have hp : 0 ≤ peak x := by linarith
  have p := at_peak x hx
  have e : ell x (peak x) (turn x) = 0 := by unfold ell peak; ring
  have d := tie_dimension _ _ _ tp h hp p
  have g := tie_ground _ _ _ tp h hp p
  have eq : A x (peak x) (turn x) - max 0 (ell x (peak x) (turn x)) =
      A x (peak x) (turn x) := by rw [e,max_self,sub_zero]
  have dimEq := congrArg (fun E => Module.finrank ℝ (space x (peak x) (turn x) E)) eq
  rw [if_pos e] at d
  exact ⟨dimEq.symm.trans d,eq ▸ g⟩

/-- At the unique maximum the two distinct singlet blocks and the
quartic triplet block are exactly the occupied blocks. -/
theorem apex_modes (x : ℝ) (hx : 0 < x) (k : Block) :
    Mode (matrices x (peak x) (turn x) k) (A x (peak x) (turn x)) ↔
      k = 0 ∨ k = 2 ∨ k = 7 := by
  obtain ⟨tp,_,tx,px,_⟩ := turn_bounds x hx
  have e : ell x (peak x) (turn x) = 0 := by unfold ell peak; ring
  simpa only [e,max_self,sub_zero,occupied,le_rfl,and_true] using
    tie_modes x (peak x) (turn x) tp (by linarith) (by linarith) (at_peak x hx) k

assert_kernel_only apex_modes
assert_kernel_only tie_dimension
assert_kernel_only tie_ground
assert_kernel_only boundary_multiplicity
assert_kernel_only apex_five

assert_kernel_only mem_space
assert_kernel_only tie_modes
end
end TetraStereo.Combinatorics.UniversalStereo.Resonance.Spin.Octahedron.Phase.Shift
