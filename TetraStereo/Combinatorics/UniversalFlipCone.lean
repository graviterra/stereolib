import TetraStereo.Combinatorics.UniversalFlipConeLift
import TetraStereo.Combinatorics.UniversalFlipApex

/-!
# A removable apex connects triangle networks

The auxiliary point can be put in each triangle plane in turn without
collapsing any triangular attachment. Its three distances in each cell
are unconstrained. Every individual flattening therefore extends to
the whole network while leaving the original sites fixed.
-/

namespace TetraStereo.Combinatorics.Universal.Flip.Cone
open HexagonStrip Set
open scoped InnerProductSpace
variable {A : Type} {B : List (Tri A)} {R : Set (A → V)} {p q : A → V}

theorem reach_plane (hp : p ∈ R) (sp : Spokes B p) (e : Tri A) :
    ∃ x, add x p ∈ augmented B R ∧ Tree.volume (add x p) (cone e) = 0 := by
  obtain ⟨x,flat,hx⟩ := free_apex B.dropLast (fun f => p (f 0)) (fun f => p (f 1))
    sp (p (e 0)) (p (e 1)) (p (e 2))
  exact ⟨x,add_mem hp hx,by rw [Tree.volume,cone_eval]; exact flat⟩

theorem spokes_of_regular {z : Option A → V} (h : Tree.Regular (B.map cone) z) :
    Spokes B (z ∘ some) := by
  intro e he bad
  have mem : cone e ∈ (B.map cone).dropLast := by
    rw [← List.map_dropLast]
    exact List.mem_map_of_mem he
  have a := h _ mem
  change z (some (e 0)) = z (some (e 1)) at bad
  change 0 < ‖z (some (e 0)) - z none‖^2 * ‖z (some (e 1)) - z none‖^2 -
    ⟪z (some (e 0)) - z none,z (some (e 1)) - z none⟫_ℝ^2 at a
  rw [bad,real_inner_self_eq_norm_sq,← sq,sub_self] at a
  exact lt_irrefl _ a

theorem cone_motion (tree : Tree.Built (B.map cone)) (conv : Along B R)
    (hp : p ∈ R) (hq : q ∈ R) (sp : Spokes B p) (sq : Spokes B q) :
    JoinedIn {z | z ∈ R ∧ Spokes B z} p q := by
  obtain ⟨x,_,hx⟩ := free_apex B.dropLast (fun f => p (f 0)) (fun f => p (f 1)) sp 0 0 0
  obtain ⟨y,_,hy⟩ := free_apex B.dropLast (fun f => q (f 0)) (fun f => q (f 1)) sq 0 0 0
  have path : JoinedIn (augmented B R) (add x p) (add y q) := by
    refine (Tree.network tree conv.lift (fun _ hz => hz.2) (add_mem hp hx) (add_mem hq hy)).mpr ?_
    intro f hf _
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨z,hz⟩ := reach_plane hp sp e
    exact ⟨_,hz⟩
  have cont : Continuous (fun z : Option A → V => z ∘ some) :=
    continuous_pi fun i => continuous_apply (some i)
  exact (path.map cont).mono (by rintro _ ⟨z,hz,rfl⟩; exact ⟨hz.1,spokes_of_regular hz.2⟩)

theorem connected (tree : Tree.Built (B.map cone)) (conv : Along B R)
    (safe : Edges B R) (ne : R.Nonempty) : IsPathConnected R := by
  obtain ⟨x,hx⟩ := ne
  exact ⟨x,hx,fun y hy => (cone_motion tree conv hx hy (safe _ hx) (safe _ hy)).mono
    (fun _ hz => hz.1)⟩

assert_kernel_only reach_plane
assert_kernel_only spokes_of_regular
assert_kernel_only cone_motion
assert_kernel_only connected

end TetraStereo.Combinatorics.Universal.Flip.Cone
