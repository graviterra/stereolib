import TetraStereo.Combinatorics.UniversalMolMirrorSeven
import Mathlib.Logic.Relation
import Mathlib.Data.Fintype.Card

/-!
# The two simple, connected, role-coloured theta covers

Each gate has a distinct internal role, so even sheets where the routes
agree give distinct paths. The plain path synchronizes sheet names at the
two ends. This forces a single conjugacy on all routes if an isomorphism
preserves the five vertex colours.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open _root_.Relation (ReflTransGen)

inductive Role
  | left | right | via (g : Gate)
  deriving DecidableEq, Fintype

abbrev Vertex := Role × Sheet

def adj (dual : Bool) (x y : Vertex) : Prop :=
  match x.1, y.1 with
  | .left, .via _ => x.2 = y.2
  | .via _, .left => y.2 = x.2
  | .right, .via g => x.2 = route dual g y.2
  | .via g, .right => y.2 = route dual g x.2
  | _, _ => False

instance (dual : Bool) : DecidableRel (adj dual) := by
  rintro ⟨r,i⟩ ⟨s,j⟩
  cases r <;> cases s <;> simp only [adj] <;> infer_instance

theorem vertex_count : Fintype.card Vertex = 35 := by
  rw [Fintype.card_prod]
  decide +kernel

theorem adj_symm (dual : Bool) : _root_.Symmetric (adj dual) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ h
  cases r <;> cases s <;> exact h

theorem adj_irrefl (dual : Bool) (x : Vertex) : ¬ adj dual x x := by
  obtain ⟨r,i⟩ := x
  cases r <;> exact id

private theorem via_count (ns : Gate → Sheet) :
    (Finset.univ.image (fun g => (Role.via g,ns g))).card = 3 := by
  rw [Finset.card_image_of_injective, Finset.card_univ]
  · decide +kernel
  intro a b h
  exact Role.via.inj (congrArg Prod.fst h)

/-- The valences are exactly three at each end and two at each internal site. -/
theorem degree (dual : Bool) (x : Vertex) :
    (Finset.univ.filter (adj dual x)).card =
      match x.1 with | .via _ => 2 | _ => 3 := by
  obtain ⟨r,i⟩ := x
  cases r with
  | left =>
    refine Eq.trans ?_ (via_count (fun _ => i))
    apply congrArg Finset.card
    ext ⟨s,j⟩
    cases s <;> simp [adj]
  | right =>
    refine Eq.trans ?_ (via_count (fun g => (route dual g).symm i))
    apply congrArg Finset.card
    ext ⟨s,j⟩
    cases s <;> simp [adj,Equiv.symm_apply_eq]
  | via g =>
    have eq : Finset.univ.filter (adj dual (.via g,i)) =
        {(.left,i),(.right,route dual g i)} := by
      ext ⟨s,j⟩
      cases s <;> simp [adj]
    rw [eq]
    simp

theorem degree_le (dual : Bool) (x : Vertex) :
    (Finset.univ.filter (adj dual x)).card ≤ 3 := by
  rw [degree]
  cases x.1 <;> simp

private theorem crossing (dual : Bool) (g : Gate) (i : Sheet) :
    ReflTransGen (adj dual) (.left,i) (.right,route dual g i) :=
  (ReflTransGen.single (show adj dual (.left,i) (.via g,i) from rfl)).tail rfl

private theorem reach_left (dual : Bool) (i : Sheet) :
    ReflTransGen (adj dual) (.left,0) (.left,i) := by
  induction i using Fin.induction with
  | zero => exact .refl
  | succ i ih =>
    have step : route dual .spin i.castSucc = i.succ := by
      change i.castSucc + 1 = i.succ
      clear ih
      revert i
      decide +kernel
    have h := (ih.trans (crossing dual .spin i.castSucc))
    rw [step] at h
    exact h.trans (ReflTransGen.symmetric (adj_symm dual) (crossing dual .plain i.succ))

private theorem reach (dual : Bool) (x : Vertex) :
    ReflTransGen (adj dual) (.left,0) x := by
  obtain ⟨r,i⟩ := x
  cases r with
  | left => exact reach_left dual i
  | right => exact (reach_left dual i).trans (crossing dual .plain i)
  | via g => exact (reach_left dual i).tail rfl

theorem connected (dual : Bool) (x y : Vertex) : ReflTransGen (adj dual) x y :=
  (ReflTransGen.symmetric (adj_symm dual) (reach dual x)).trans (reach dual y)

/-- Forward edge preservation suffices because the vertex permutation
already respects the roles and each transition has a unique endpoint. -/
theorem induces (σ : Equiv.Perm Vertex) (roles : ∀ x, (σ x).1 = x.1)
    (edges : ∀ x y, adj false x y → adj true (σ x) (σ y)) :
    ∃ u : Equiv.Perm Sheet, ∀ g i, u (route false g i) = route true g (u i) := by
  let f (r : Role) (i : Sheet) := (σ (r,i)).2
  have form (r : Role) (i : Sheet) : σ (r,i) = (r,f r i) := Prod.ext (roles (r,i)) rfl
  have inj : Function.Injective (f .left) := by
    intro i j h
    have e : σ (.left,i) = σ (.left,j) := by rw [form,form,h]
    exact congrArg Prod.snd (σ.injective e)
  have path (g : Gate) (i : Sheet) :
      f .right (route false g i) = route true g (f .left i) := by
    have l := edges (.left,i) (.via g,i) rfl
    have r := edges (.via g,i) (.right,route false g i) rfl
    rw [form,form] at l r
    change f .left i = f (.via g) i at l
    rw [l]
    exact r
  refine ⟨Equiv.ofBijective _ ⟨inj,Finite.surjective_of_injective inj⟩,fun g i => ?_⟩
  change f .left (route false g i) = route true g (f .left i)
  exact (path .plain (route false g i)).symm.trans (path g i)

assert_kernel_only vertex_count
assert_kernel_only adj_symm
assert_kernel_only adj_irrefl
assert_kernel_only degree
assert_kernel_only degree_le
assert_kernel_only connected
assert_kernel_only induces

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
