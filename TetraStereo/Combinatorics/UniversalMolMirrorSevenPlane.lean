import TetraStereo.Combinatorics.UniversalMolMirrorSevenPose

/-!
# Three colour classes determine the plane

Any permutation preserving the gate marks permutes each class of seven
internal sites. The three class centroids are fixed under every motion
realizing this permutation. They are noncollinear and in the horizontal
plane, so the sole improper motion possible is reflection in that plane.
The proof does not assume that edges are preserved.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open HexagonStrip MolIdeal

noncomputable def gateCenter (a : Gate) : V :=
  !₂[6 + (if a = .plain then 1 else 0),3 + (offset a : ℝ),0]

private theorem sum_coordinate (f : Sheet → V) (j : Fin 3) :
    (∑ i, f i) j = ∑ i, f i j :=
  map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j) f Finset.univ

theorem gate_center (a : Gate) :
    Centered.center (fun i : Sheet => pose (.via a,i)) = gateCenter a := by
  have basic : (∑ i : Sheet, (i.val : ℝ)) = 21 := by
    norm_num [Sheet,Fin.sum_univ_succ]
  have perm : (∑ i : Sheet, ((route false a i).val : ℝ)) = 21 :=
    (Equiv.sum_comp (route false a) (fun i => (i.val : ℝ))).trans basic
  have n : Fintype.card Sheet = 7 := Fintype.card_fin _
  ext j
  rw [Centered.center,PiLp.smul_apply,sum_coordinate]
  fin_cases j <;>
    simp [pose,gateCenter,Finset.sum_add_distrib,perm,basic,n]
  · split_ifs <;> ring
  · ring

theorem gate_good : Good (gateCenter .plain) (gateCenter .spin) (gateCenter .flip) := by
  apply good_of_vol (x := !₂[0,0,1])
  simp [Three.vol,det,gateCenter,offset]
  norm_num

theorem gate_fixed (σ : Equiv.Perm Vertex) {g : V → V} (iso : Isometry g)
    (m : ∀ x, mark (σ x).1 = mark x.1) (e : ∀ x, g (pose x) = pose (σ x))
    (a : Gate) : g (gateCenter a) = gateCenter a := by
  let s := fun i : Sheet => (σ (.via a,i)).2
  have eq (i : Sheet) : σ (.via a,i) = (.via a,s i) := by
    refine Prod.ext ?_ rfl
    have h : mark (σ (.via a,i)).1 = some a := m _
    generalize (σ (.via a,i)).1 = r at h ⊢
    cases r <;> simp [mark] at h ⊢
    exact h
  have inj : Function.Injective s := by
    intro i j h
    have t : σ (.via a,i) = σ (.via a,j) := by rw [eq,eq,h]
    exact congrArg Prod.snd (σ.injective t)
  let τ := Equiv.ofBijective s ⟨inj,Finite.surjective_of_injective inj⟩
  rw [← gate_center]
  refine Centered.center_map τ iso (fun i => ?_)
  rw [e,eq]
  rfl

theorem plane_forced (σ : Equiv.Perm Vertex) {g : V → V} (iso : Michel.improper g)
    (m : ∀ x, mark (σ x).1 = mark x.1) (e : ∀ x, g (pose x) = pose (σ x)) :
    g = Michel.reflection := by
  have h := gate_fixed σ iso.1 m e
  have t := triangle_of_improper iso (h .plain) (h .spin) (h .flip)
  have r (a : Gate) : Michel.reflection (gateCenter a) = gateCenter a := by
    ext j
    fin_cases j <;> simp [Michel.reflection,gateCenter]
  exact (register_unique gate_good t).unique ⟨iso,h _,h _,h _⟩
    ⟨Michel.reflection_improper,r _,r _,r _⟩

assert_kernel_only gate_center
assert_kernel_only gate_good
assert_kernel_only gate_fixed
assert_kernel_only plane_forced

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
