import TetraStereo.Combinatorics.UniversalMolMirrorTheta

/-!
# The two covers agree after exchanging the ends

Reverse the sheet numbering and interchange the two ends of every path.
The image of an internal vertex must use the reflected *exit* sheet as
its new entry sheet. Each gate colour is retained.
-/
namespace TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven

def exchange : Role → Role
  | .left => .right
  | .right => .left
  | .via g => .via g

@[simp] theorem exchange_exchange (r : Role) : exchange (exchange r) = r := by
  cases r <;> rfl

def reflect (i : Sheet) : Sheet := 6 - i

@[simp] theorem reflect_reflect : ∀ i : Sheet, reflect (reflect i) = i := by
  decide +kernel

private theorem reflect_inj : Function.Injective reflect :=
  Function.Involutive.injective reflect_reflect

theorem reverse_path : ∀ (dual : Bool) (g : Gate) (i : Sheet),
    route (!dual) g (reflect (route dual g i)) = reflect i := by
  decide +kernel

private def reverseCover (dual : Bool) : Vertex → Vertex
  | (.left,i) => (.right, reflect i)
  | (.right,i) => (.left, reflect i)
  | (.via g,i) => (.via g, reflect (route dual g i))

private theorem inverse (dual : Bool) (x : Vertex) :
    reverseCover (!dual) (reverseCover dual x) = x := by
  obtain ⟨r,i⟩ := x
  cases r <;> simp [reverseCover,reverse_path]

def D : Equiv.Perm Vertex :=
  ⟨reverseCover false,reverseCover true,inverse false,inverse true⟩

theorem D_roles (x : Vertex) : (D x).1 = exchange x.1 := by
  obtain ⟨r,i⟩ := x
  cases r <;> rfl

theorem D_symm_roles (x : Vertex) : (D.symm x).1 = exchange x.1 := by
  obtain ⟨r,i⟩ := x
  cases r <;> rfl

theorem D_adj (x y : Vertex) : adj false x y ↔ adj true (D x) (D y) := by
  have step (g : Gate) (i : Sheet) :
      route true g (reflect (route false g i)) = reflect i := reverse_path false g i
  change adj false x y ↔ adj true (reverseCover false x) (reverseCover false y)
  obtain ⟨r,i⟩ := x
  obtain ⟨s,j⟩ := y
  cases r <;> cases s <;> simp [adj,reverseCover,step,reflect_inj.eq_iff]

assert_kernel_only exchange_exchange
assert_kernel_only reflect_reflect
assert_kernel_only reverse_path
assert_kernel_only D_roles
assert_kernel_only D_symm_roles
assert_kernel_only D_adj

end TetraStereo.Combinatorics.UniversalStereo.MolMirror.Seven
