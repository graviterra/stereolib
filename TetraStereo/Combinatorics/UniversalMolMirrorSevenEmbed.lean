import TetraStereo.Combinatorics.UniversalMolMirrorSevenPose

/-!
# Straight bonds of the seven-sheet linkage have disjoint interiors

Orient each leg from the outer plane toward the middle. An interior
point's height determines both its side and its interpolation parameter.
The second coordinate then identifies the middle vertex, which has
exactly one neighbour on that side. These two coordinates already
separate bond interiors, although the projection merges outer vertices.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
open HexagonStrip

def OpenBond (x y : Vertex) (z : V) : Prop :=
  ∃ t : ℝ, 0 < t ∧ t < 1 ∧ (1-t) • pose x + t • pose y = z

private theorem flip_bond {x y : Vertex} {z : V} (h : OpenBond x y z) :
    OpenBond y x z := by
  obtain ⟨t,a,b,e⟩ := h
  exact ⟨1-t,by linarith,by linarith,by rw [sub_sub_cancel,add_comm,e]⟩

private def outer (s : Bool) (g : Gate) (i : Sheet) : Vertex :=
  if s then (.right,route false g i) else (.left,i)

private def Leg (x y : Vertex) (s : Bool) (g : Gate) (i : Sheet) :=
  (x = outer s g i ∧ y = (.via g,i)) ∨ (x = (.via g,i) ∧ y = outer s g i)

private theorem leg_of_adj {x y : Vertex} (h : adj false x y) :
    ∃ s g i, Leg x y s g i := by
  obtain ⟨r,i⟩ := x
  obtain ⟨q,j⟩ := y
  cases r <;> cases q <;> simp only [adj] at h <;> try contradiction
  · rename_i g
    exact ⟨false,g,j,.inl ⟨Prod.ext rfl h,rfl⟩⟩
  · rename_i g
    exact ⟨true,g,j,.inl ⟨Prod.ext rfl h,rfl⟩⟩
  · rename_i g
    exact ⟨false,g,i,.inr ⟨rfl,Prod.ext rfl h⟩⟩
  · rename_i g
    exact ⟨true,g,i,.inr ⟨rfl,Prod.ext rfl h⟩⟩

private theorem coordinates {x y : Vertex} {z : V} (h : adj false x y) (b : OpenBond x y z) :
    ∃ s g i, Leg x y s g i ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      z 2 = (1-t) * (if s then 7 else -7) ∧ z 1 = t * ((i.val:ℝ) + offset g) := by
  obtain ⟨s,g,i,l⟩ := leg_of_adj h
  refine ⟨s,g,i,l,?_⟩
  have b' : OpenBond (outer s g i) (.via g,i) z := by
    rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact b
    exact flip_bond b
  obtain ⟨t,lo,hi,rfl⟩ := b'
  refine ⟨t,lo,hi,?_⟩
  cases s <;> simp [outer,pose,PiLp.smul_apply,PiLp.add_apply]

theorem no_vertex {x y : Vertex} (xy : adj false x y) (w : Vertex) :
    ¬ OpenBond x y (pose w) := by
  intro b
  obtain ⟨s,g,i,_,t,lo,hi,h,_⟩ := coordinates xy b
  obtain ⟨r,j⟩ := w
  cases s <;> cases r <;> simp [pose] at h <;> linarith only [lo,hi,h]

/-- Even agreement in the last two coordinates identifies an open bond. -/
theorem projection_unique {x y u v : Vertex} {z w : V}
    (xy : adj false x y) (uv : adj false u v) (a : OpenBond x y z) (b : OpenBond u v w)
    (h : z 2 = w 2) (k : z 1 = w 1) : (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  obtain ⟨s,g,i,l,t,lo,hi,hz,kz⟩ := coordinates xy a
  obtain ⟨r,f,j,m,t',lo',hi',hw,kw⟩ := coordinates uv b
  rw [hz,hw] at h
  have e : s = r ∧ t = t' := by
    cases s <;> cases r <;> norm_num at h ⊢ <;> linarith
  obtain ⟨rfl,rfl⟩ := e
  rw [kz,kw] at k
  have eq := mul_left_cancel₀ lo.ne' k
  obtain ⟨rfl,rfl⟩ := offset_unique g f i j (by exact_mod_cast eq)
  rcases l with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp

theorem interior_disjoint {x y u v : Vertex} {z : V}
    (xy : adj false x y) (uv : adj false u v) (a : OpenBond x y z) (b : OpenBond u v z) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := projection_unique xy uv a b rfl rfl

assert_kernel_only no_vertex
assert_kernel_only projection_unique
assert_kernel_only interior_disjoint

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
