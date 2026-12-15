import TetraStereo.Combinatorics.UniversalPackingGlue

/-!
# Decision with three shared parameters per anchor and one per bridge

Public names are eliminated globally. There is no global quantification
of the Cartesian copies used in local tests. Every actual drawing maps
to exactly one public parameter tuple, independent of these copies.
-/
namespace TetraStereo.Combinatorics.Universal.Packing
open HexagonStrip
open UniversalStereo UniversalCarbon
variable {J B : Type}

variable (r : B → Arms J) (js : List J) (bs : List B) (cs : List (Constraint (Site J B)))

def Drawing (p : Site J B → V) : Prop :=
  (∀ x, (r x).Fits (fun j => p (.inl j)) (p (.inr x))) ∧ Realizes cs p

noncomputable def pack (p : Site J B → V) : Name J B → ℝ
  | .inl (.inl (i,k)) => p (.inl i) k
  | .inl (.inr x) => key (p (.inl (r x).a)) (p (.inl (r x).b)) (p (.inr x))
  | .inr _ => 0

theorem read_pack {p : Site J B → V} (h : Drawing r cs p) : Reads r (pack r p) p := by
  have a : anchor (pack r p) = fun j => p (.inl j) := by funext j; ext i; rfl
  unfold Reads
  rw [a]
  exact ⟨fun _ => rfl,fun x => ⟨h.1 x,rfl⟩⟩

theorem Reads.pack_eq {p : Site J B → V} {ρ : Name J B → ℝ} (h : Reads r ρ p)
    (v : Coord J ⊕ B) : pack r p (.inl v) = ρ (.inl v) := by
  rcases v with ⟨i,k⟩|x
  · exact congrArg (fun a : V => a k) (h.1 i)
  rw [pack,h.1,h.1]
  exact (h.2 x).2

def sites := (js.map (Sum.inl : J → Site J B)) ++ (bs.map Sum.inr)

def names : List (Name J B) :=
  ((coordinates js).map (fun z => Sum.inl (.inl z))) ++ bs.map (fun x => .inl (.inr x))

theorem names_length : (names js bs).length = js.length * 3 + bs.length := by
  have len : (coordinates js).length = js.length * 3 :=
    (List.length_product js (List.finRange 3)).trans (by rw [List.length_finRange])
  rw [names,List.length_append,List.length_map,List.length_map,len]

theorem covers_sites (j : ∀ i, i ∈ js) (b : ∀ x, x ∈ bs) : ∀ i, i ∈ sites js bs := by
  rintro (i|x) <;> simp [sites,j,b]

variable [DecidableEq J] [DecidableEq B]

def instanceTest := joint r bs (sites js bs) cs

def solve := decideSat (names js bs) (instanceTest r js bs cs)

theorem solve_iff (j : ∀ i, i ∈ js) (b : ∀ x, x ∈ bs) :
    solve r js bs cs = true ↔ ∃ p, Drawing r cs p := by
  simp only [solve,decideSat,Formula.check_iff,project_iff,instanceTest,
    joint_iff r bs _ cs b (covers_sites js bs j b)]
  constructor
  · rintro ⟨ρ,_,p,⟨h,k⟩,_⟩
    refine ⟨p,?_,k⟩
    have a := funext h.1
    rw [a]
    exact fun x => (h.2 x).1
  rintro ⟨p,g⟩
  have h := read_pack r cs g
  refine ⟨pack r p,?_,p,⟨h,g.2⟩,fun _ k => Reads.unique r k.1 h⟩
  rintro ((z|x)|v) hn
  · exact (hn (List.mem_append_left _ (List.mem_map.mpr ⟨z,covers_coordinates js j z,rfl⟩))).elim
  · exact (hn (List.mem_append_right _ (List.mem_map.mpr ⟨x,b x,rfl⟩))).elim
  simp [pack]

assert_kernel_only read_pack
assert_kernel_only Reads.pack_eq
assert_kernel_only names_length
assert_kernel_only solve_iff
end TetraStereo.Combinatorics.Universal.Packing
