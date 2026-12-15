import TetraStereo.Combinatorics.UniversalPlaneMultiplicityHub

/-!
# All normalized distance assemblies at a fixed common squared leg length

The assignment fixes the core, including both polarities of every copy.
The hub signs are independent. No sign combination introduces a collision
because hubs project into disjoint first-coordinate intervals and avoid
the plane containing all literals.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Multiplicity
open NAE HexagonStrip HexagonCage
noncomputable section
variable {n m : ℕ} (C : Fin m → Clause n) (d : ℝ)

abbrev Solutions := {s : Fin n → Bool // ∀ j, Accepts s (C j)}

abbrev Codes := Solutions C × (Fin m → Bool)

/-- An injective placement of the labelled core and hubs satisfying only
the anchor rows, the copy distances and the specified leg lengths. -/
abbrev Realizations := {p : Sites n m → V // Function.Injective p ∧
  (frame _).Reads (p ∘ Sum.inl) ∧ Wired C (p ∘ Sum.inl) ∧
  Legs d d (p ∘ Sum.inl) (p ∘ Sum.inr)}

theorem nonempty_iff : Nonempty (Realizations C d) ↔ System C d d := by
  constructor
  · rintro ⟨⟨p,h,r,w,l⟩⟩
    refine ⟨p ∘ Sum.inl,p ∘ Sum.inr,?_,r,w,l⟩
    have e : Sum.elim (p ∘ Sum.inl) (p ∘ Sum.inr) = p := by
      funext i
      cases i <;> rfl
    exact e.symm ▸ h
  rintro ⟨p,z,h,r,w,l⟩
  exact ⟨⟨Sum.elim p z,h,r,w,l⟩⟩

def hubs (s : Fin n → Bool) (u : Fin m → Bool) (j : Fin m) :=
  site (center n j) d (eval s (C j).1) (eval s (C j).2.1) (eval s (C j).2.2) (u j)

def model (x : Codes C) : Sites n m → V :=
  Sum.elim (NAE.point (bits (expanded C x.1.val))) (hubs C d x.1.val x.2)

theorem exact_legs (hd : 5/2 < d) (s : Fin n → Bool) (z : Fin m → V) :
    Legs d d (NAE.point (bits (expanded C s))) z ↔
    (∀ j, Accepts s (C j)) ∧ ∃ u, z = hubs C d s u := by
  have one (j : Fin m) :
      Hub.Band (center n j) d d (eval (expanded C s) (slot n j 0))
        (eval (expanded C s) (slot n j 1)) (eval (expanded C s) (slot n j 2)) (z j) ↔
      Accepts s (C j) ∧ ∃ u, z j = site (center n j) d (eval s (C j).1)
        (eval s (C j).2.1) (eval s (C j).2.2) u := by
    rw [copied,copied,copied]
    simp only [Hub.Band,Set.Icc_self,Set.mem_singleton_iff]
    exact site_iff hd
  rw [legs_iff]
  simp only [one]
  constructor
  · intro h
    choose u hu using fun j => (h j).2
    exact ⟨fun j => (h j).1,u,funext hu⟩
  rintro ⟨sat,u,rfl⟩ j
  exact ⟨sat j,u j,rfl⟩

def realize (hd : 5/2 < d) (x : Codes C) : Realizations C d :=
  ⟨model C d x,layout_separated (g := expanded C x.1.val) (q := hubs C d x.1.val x.2)
    (fun _ => Hub.near _ _ _ _) (fun _ => side_ne hd _ _ _),reads _,
    (wired_iff C _).mpr (fun j k => (copied C x.1.val j k).trans (original C _ _).symm),
    (exact_legs C d hd _ _).mpr ⟨x.1.property,x.2,rfl⟩⟩

theorem normalized_model (hd : 5/2 < d) (p : Realizations C d) :
    ∃ x : Codes C, Proper p.val (model C d x) := by
  have inj : Function.Injective (p.val ∘ Sum.inl) := p.property.1.comp Sum.inl_injective
  obtain ⟨_,g,⟨R,b,dr,e⟩,_⟩ := normalized C p.property.2.1 inj p.property.2.2.1
  let z (j : Fin m) := R (p.val (.inr j)) + b
  have mo : Proper p.val (Sum.elim (NAE.point (bits g)) z) := by
    refine ⟨R,b,dr,?_⟩
    rintro (i|j)
    · exact e i
    rfl
  have wireOK : Wired C (NAE.point (bits g)) := fun j k =>
    (proper_distances mo (.inl _) (.inl _)).symm.trans (p.property.2.2.1 j k)
  have legs : Legs d d (NAE.point (bits g)) z := fun j k => by
    have ok := p.property.2.2.2 j k
    change ‖p.val (.inr j) - p.val (.inl _)‖^2 ∈ _ at ok
    rw [proper_distances mo] at ok
    exact ok
  obtain ⟨s,rfl⟩ := forced C wireOK
  obtain ⟨sat,u,eq⟩ := (exact_legs C d hd s z).mp legs
  rw [eq] at mo
  exact ⟨(⟨s,sat⟩,u),mo⟩

theorem core_motion {p q : Sites n m → V} (mo : Proper p q) :
    Proper (p ∘ Sum.inl) (q ∘ Sum.inl) := by
  obtain ⟨R,b,h,e⟩ := mo
  exact ⟨R,b,h,fun i => e (.inl i)⟩

theorem model_unique (hd : 5/2 < d) {x y : Codes C}
    (mo : Proper (model C d x) (model C d y)) : x = y := by
  obtain ⟨s,u⟩ := x
  obtain ⟨r,v⟩ := y
  have eq : assignment (NAE.point (bits (expanded C s.val))) =
      assignment (NAE.point (bits (expanded C r.val))) := assignment_invariant (core_motion mo)
  rw [assignment_point,assignment_point] at eq
  obtain rfl : s = r := Subtype.ext (expanded_injective C eq)
  suffices u = v by rw [this]
  funext j
  have meas : ‖hubs C d s.val u j - NAE.point (bits (expanded C s.val)) (.inl 2)‖^2 =
      ‖hubs C d s.val v j - NAE.point (bits (expanded C s.val)) (.inl 2)‖^2 :=
    proper_distances mo (.inr j) (.inl (.inl 2))
  have anchor : NAE.point (bits (expanded C s.val)) (.inl 2) = !₂[0,1,0] := by
    norm_num [NAE.point,X,Y,Z,Fin.ext_iff]
  rw [anchor] at meas
  exact side_detected hd meas

assert_kernel_only nonempty_iff
assert_kernel_only exact_legs
assert_kernel_only normalized_model
assert_kernel_only model_unique
end
end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies.Multiplicity
