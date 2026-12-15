import TetraStereo.Combinatorics.UniversalPlaneGraph

/-!
# Small integer certificates for the constructed distance graphs

Every feasible output of this construction has some placement on
the quarter lattice. Multiplying coordinates by four gives a bounded
integer witness for a graph with natural squared distances. The final
predicate on that graph uses only integer arithmetic and distinctness.
The assertion concerns existence of such a witness for this family.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
open NAE HexagonStrip

variable {n m : ℕ} {I : Type}

abbrev GridPoint := Fin 3 → ℤ

noncomputable def quarter (v : GridPoint) : V :=
  WithLp.toLp 2 fun i => (v i:ℝ)/4

theorem quarter_injective : Function.Injective quarter := by
  intro v w e
  funext i
  have h : (v i:ℝ)/4 = (w i:ℝ)/4 := congrArg (fun x : V => x i) e
  simpa using h

def Bounded (B : ℕ) (p : I → GridPoint) := ∀ i t, |p i t| ≤ (B:ℤ)

def QuarterEmbedded (B : ℕ) (es : List (Link I)) :=
  ∃ p : I → GridPoint, Bounded B p ∧ Function.Injective p ∧
    ∀ e ∈ es, ‖quarter (p e.1) - quarter (p e.2.1)‖^2 = (e.2.2:ℝ)

private def Small (N : ℕ) (x : ℝ) :=
  ∃ d : ℤ, |d| ≤ ((4*(N+1):ℕ):ℤ) ∧ x = (d:ℝ)/4

private theorem small_unit {N : ℕ} {x : ℝ} (h : x = 0 ∨ x = 1 ∨ x = -1) : Small N x := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by rw [abs_zero]; omega,by norm_num⟩
  · exact ⟨4,by rw [abs_of_nonneg (by decide)]; omega,by norm_num⟩
  exact ⟨-4,by rw [abs_neg,abs_of_nonneg (by decide)]; omega,by norm_num⟩

private theorem small_point (g : Fin n → Bool) (i : Label n) (k : Fin 3) :
    Small n (NAE.point (bits g) i k) := by
  cases i with
  | inl i =>
    apply small_unit
    fin_cases k <;> fin_cases i <;> norm_num [NAE.point,X,Y,Z,Fin.ext_iff]
  | inr l =>
    fin_cases k
    · change Small n (t l:ℝ)
      refine ⟨4*((l.1.val:ℤ)+2),abs_le.mpr ⟨by omega,by omega⟩,?_⟩
      simp only [t]
      push_cast
      ring
    · exact small_unit (Or.inl (by simp [NAE.point,Y]))
    change Small n (sign (bits g (.inr l)))
    apply small_unit
    cases bits g (.inr l) <;> simp [sign]

private theorem small_hub (n : ℕ) (j : Fin m) (a b c : Bool) (k : Fin 3) :
    Small (n+3*m) (Hub.point (center n j) a b c k) := by
  obtain ⟨x,y,z⟩ := Hub.point_coords (center n j) a b c
  let dx : ℤ := if a = c then 0 else if a = b then -2 else 2
  let dy : ℤ := if a = c then 4 else 1
  let dz : ℤ := if a = c then (if a then 1 else -1) else if b then -2 else 2
  have offsets : ((Hub.offset a b c).1:ℝ) = (dx:ℝ)/4 ∧
      ((Hub.offset a b c).2.1:ℝ) = (dy:ℝ)/4 ∧
      ((Hub.offset a b c).2.2:ℝ) = (dz:ℝ)/4 := by
    cases a <;> cases b <;> cases c <;> norm_num [Hub.offset,dx,dy,dz]
  fin_cases k
  · change Small (n+3*m) (Hub.point (center n j) a b c 0)
    refine ⟨4*((n:ℤ)+3*j.val+3)+dx,?_,?_⟩
    · unfold dx
      split_ifs <;> exact abs_le.mpr ⟨by omega,by omega⟩
    rw [x,offsets.1]
    unfold center
    push_cast
    ring
  · change Small (n+3*m) (Hub.point (center n j) a b c 1)
    refine ⟨dy,?_,y.trans offsets.2.1⟩
    unfold dy
    split_ifs <;> exact abs_le.mpr ⟨by omega,by omega⟩
  change Small (n+3*m) (Hub.point (center n j) a b c 2)
  refine ⟨dz,?_,z.trans offsets.2.2⟩
  unfold dz
  split_ifs <;> exact abs_le.mpr ⟨by omega,by omega⟩

theorem grid_layout (g : Fin (n+3*m) → Bool) :
    ∃ p : Sites n m → GridPoint, Bounded (4*(n+3*m+1)) p ∧
      ∀ i, quarter (p i) = layout g i := by
  have all (i : Sites n m) (k : Fin 3) : Small (n+3*m) (layout g i k) := by
    cases i with
    | inl i => exact small_point g i k
    | inr j => exact small_hub n j _ _ _ k
  unfold Small at all
  choose p bound eq using all
  exact ⟨p,bound,fun i => by ext k; exact (eq i k).symm⟩

variable (C : Fin m → Clause n)

theorem quarter_iff :
    Embedded (links C) ↔ QuarterEmbedded (4*(n+3*m+1)) (links C) := by
  constructor
  · intro h
    obtain ⟨s,sat⟩ := (embedded_iff C).mp h
    obtain ⟨g,old,copy⟩ := extension C s
    have wired : Wired C (NAE.point (bits g)) :=
      (wired_iff C g).mpr fun j k => (copy j k).trans (old _).symm
    have legs : Legs (n := n) (m := m) (41/16) (41/16) (NAE.point (bits g)) (apex g) := by
      apply (legs_iff _ _ g (apex g)).mpr
      intro j
      have good : ¬ (eval g (slot n j 0) = eval g (slot n j 1) ∧
          eval g (slot n j 1) = eval g (slot n j 2)) := by
        rw [copy,copy,copy]
        exact sat j
      obtain ⟨a,b,c⟩ := Hub.fits (center n j) _ _ _ good
      simp only [Hub.Band,apex,a,b,c,Set.Icc_self,Set.mem_singleton_iff,and_self]
    have dist := (placement_iff C _ _).mpr ⟨reads (bits g),wired,legs⟩
    obtain ⟨p,bound,eq⟩ := grid_layout (n := n) (m := m) g
    refine ⟨p,bound,fun i j e => ?_,fun e he => ?_⟩
    · apply layout_injective (n := n) (m := m) g
      rw [← eq,← eq,e]
    rw [eq,eq]
    exact dist e he
  rintro ⟨p,_,inj,dist⟩
  exact ⟨quarter ∘ p,quarter_injective.comp inj,dist⟩

theorem quarter3 :
    Three.Sat C ↔ QuarterEmbedded (4*(n+7*m+2)) (instance3 C) := by
  rw [reduction3,instance3,quarter_iff]
  have eq : n+m+1+3*(Three.expand C).length+1 = n+7*m+2 := by rw [Three.size]; omega
  rw [eq]

abbrev NatLink (I : Type) := I × I × ℕ

/-- Clear the common denominator. This map is used only on the constructed
edges, where the scaled rational is proved to be a natural number. -/
def scale16 (e : Link I) : NatLink I := (e.1,e.2.1,(16*e.2.2).num.natAbs)

def integerGraph := (instance3 C).map scale16

def IntegerEmbedded (B : ℕ) (es : List (NatLink I)) :=
  ∃ p : I → GridPoint, Bounded B p ∧ Function.Injective p ∧
    ∀ e ∈ es, (∑ t : Fin 3, (p e.1 t - p e.2.1 t)^2) = (e.2.2:ℤ)

theorem integerGraph_length : (integerGraph C).length = 15+6*n+54*m := by
  rw [integerGraph,List.length_map,(size3 C).2]

theorem scaled_edge (e) (he : e ∈ instance3 C) :
    (scale16 e).2.2 ≤ 16*((n+7*m+2)^2+2) ∧ 16*e.2.2 = ((scale16 e).2.2:ℚ) := by
  obtain ⟨d,b,eq⟩ := bounded3 C e he
  simp only [scale16,eq]
  simpa using b

theorem integerGraph_bound (e) (he : e ∈ integerGraph C) :
    e.2.2 ≤ 16*((n+7*m+2)^2+2) := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
  exact (scaled_edge C v hv).1

theorem lattice_distance (v w : GridPoint) :
    ((∑ t : Fin 3, (v t - w t)^2 : ℤ):ℝ) = 16*‖quarter v - quarter w‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [quarter,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
  push_cast
  ring

theorem integer3 :
    Three.Sat C ↔ IntegerEmbedded (4*(n+7*m+2)) (integerGraph C) := by
  rw [quarter3,QuarterEmbedded,IntegerEmbedded,integerGraph]
  apply exists_congr
  intro p
  simp only [List.forall_mem_map]
  apply and_congr_right'
  apply and_congr_right'
  apply forall_congr'
  intro e
  apply forall_congr'
  intro he
  have eq : ((scale16 e).2.2:ℝ) = 16*(e.2.2:ℝ) := by
    exact_mod_cast (scaled_edge C e he).2.symm
  rw [← Int.cast_inj (α := ℝ),Int.cast_natCast,lattice_distance,eq]
  exact (mul_right_inj' (by norm_num : (16:ℝ) ≠ 0)).symm

assert_kernel_only quarter_injective
assert_kernel_only grid_layout
assert_kernel_only quarter_iff
assert_kernel_only quarter3
assert_kernel_only integerGraph_length
assert_kernel_only scaled_edge
assert_kernel_only integerGraph_bound
assert_kernel_only lattice_distance
assert_kernel_only integer3

end TetraStereo.Combinatorics.UniversalStereo.Plane.Copies
