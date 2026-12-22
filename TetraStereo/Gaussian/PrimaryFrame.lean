import TetraStereo.Gaussian.PrimaryWires

/-!
# Graviterra — packing by reindexing a common coordinate frame

Each old stage space is identified with a finite power of a common
coordinate space, as is one probe wire. Equality of the resulting
cardinalities gives an explicit packing equivalence onto all h wires.
Simultaneous equivariance follows coordinatewise, including empty rows.
-/

noncomputable section
namespace Graviterra.Primary.Wire
open LinearMap Chain
variable {K P V I Q : Type*} [Field K] [AddCommGroup P] [Module K P]
  [AddCommGroup V] [Module K V] [AddCommGroup Q] [Module K Q]
  {h d : ℕ} {W : I → Wire K V} {c : I → ℕ}

abbrev Cells (W : I → Wire K V) (c : I → ℕ) :=
  (i : I) × Fin ((W i).n+1) × Fin (c i)

def atCell (x : domain W) (i : I) (j : Fin ((W i).n+1)) : (W i).space :=
  ⟨x.val i j,mem_box.mp (Submodule.mem_pi.mp x.property i (Set.mem_univ _)) j⟩

variable (E : ∀ i, (W i).space ≃ₗ[K] (Fin (c i) → Q)) (F : P ≃ₗ[K] (Fin d → Q))

def encode : domain W ≃ₗ[K] (Cells W c → Q) where
  toFun x u := E u.1 (atCell x u.1 u.2.1) u.2.2
  invFun y := ⟨fun i j => ((E i).symm (fun k => y ⟨i,j,k⟩)).val,
    Submodule.mem_pi.mpr (fun i _ => mem_box.mpr fun j =>
      ((E i).symm (fun k => y ⟨i,j,k⟩)).property)⟩
  left_inv x := by
    apply Subtype.ext
    funext i j
    change ((E i).symm (E i (atCell x i j))).val = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  right_inv y := by
    funext u
    rcases u with ⟨i,j,k⟩
    change E i ((E i).symm (fun b => y ⟨i,j,b⟩)) k = _
    rw [LinearEquiv.apply_symm_apply]
  map_add' x y := by
    funext u
    rcases u with ⟨i,j,k⟩
    exact congrFun ((E i).map_add (atCell x i j) (atCell y i j)) k
  map_smul' r x := by
    funext u
    rcases u with ⟨i,j,k⟩
    exact congrFun ((E i).map_smul r (atCell x i j)) k

def unfoldTarget (h : ℕ) : (⊤ : Submodule K (Fin h → P)) ≃ₗ[K] (Fin h × Fin d → Q) where
  toFun y j := F (y.val j.1) j.2
  invFun z := ⟨fun j => F.symm (fun k => z (j,k)),Submodule.mem_top⟩
  left_inv y := by
    apply Subtype.ext
    funext j
    exact F.symm_apply_apply (y.val j)
  right_inv z := by
    funext j
    exact congrFun (F.apply_symm_apply (fun k => z (j.1,k))) j.2
  map_add' x y := by
    funext j
    exact congrFun (F.map_add (x.val j.1) (y.val j.1)) j.2
  map_smul' r x := by
    funext j
    exact congrFun (F.map_smul r (x.val j.1)) j.2

variable (e : Fin h × Fin d ≃ Cells W c)

def reindex : (Cells W c → Q) ≃ₗ[K] (Fin h × Fin d → Q) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := funext fun i => congrArg x (e.apply_symm_apply i)
  right_inv x := funext fun i => congrArg x (e.symm_apply_apply i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def frame : domain W ≃ₗ[K] (⊤ : Submodule K (Fin h → P)) :=
  (encode E).trans ((reindex e).trans (unfoldTarget F h).symm)

theorem frame_coordinate (x : domain W) (j : Fin h) (k : Fin d) :
    F ((frame E F e x).val j) k = encode E x (e (j,k)) := by
  have t : unfoldTarget F h (frame E F e x) = reindex e (encode E x) :=
    (unfoldTarget F h).apply_symm_apply _
  exact congrFun t (j,k)

def homogeneous (T : Module.End K V) (A : Module.End K P) (C : Module.End K Q) :=
  (∀ i (x y : (W i).space), T x.val = y.val → ∀ k, E i y k = C (E i x k)) ∧
  (∀ x k, F (A x) k = C (F x k))

theorem frame_equivariant {T : Module.End K V} {A : Module.End K P}
    {C : Module.End K Q} (same : homogeneous E F T A C)
    (x y : domain W) (act : test W T x.val = y.val) :
    probe A (frame E F e x).val = (frame E F e y).val := by
  funext j
  apply F.injective
  funext k
  change F (A ((frame E F e x).val j)) k = _
  rw [same.2,frame_coordinate,frame_coordinate]
  let u := e (j,k)
  exact (same.1 u.1 (atCell x u.1 u.2.1) (atCell y u.1 u.2.1)
    (congrFun (congrFun act u.1) u.2.1) u.2.2).symm

end Graviterra.Primary.Wire

#print axioms Graviterra.Primary.Wire.encode
#print axioms Graviterra.Primary.Wire.frame
#print axioms Graviterra.Primary.Wire.frame_equivariant
