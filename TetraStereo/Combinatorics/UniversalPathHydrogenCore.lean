import TetraStereo.Combinatorics.UniversalPathReachCore
import TetraStereo.Combinatorics.UniversalPathHydrogen

/-!
# One consistent assignment of methylene hydrogens

Each carbon may exchange its own two hydrogen labels. A single
assignment used across all three-hop observations still fixes every
carbon distance if the carbons form a connected dominating core of
nonflat closed stars. One ideal hydrogen suffices to certify each
such star, with arbitrary positive bond scaling at each carbon.
-/

namespace TetraStereo.Combinatorics.UniversalStereo.Path.Decorated

open HexagonStrip Atlas.Height Reach
open scoped InnerProductSpace
noncomputable section

abbrev Site (I : Type) := I × Option Bool

variable {I : Type} {E : Site I → Site I → Prop} {p q : Site I → V} {b : I → Bool}

def carbon (i : I) : Site I := (i,none)

def carbons (I : Type) : Set (Site I) := Set.range carbon

def exchange (b : I → Bool) : Site I → Site I
  | (i,none) => (i,none)
  | (i,some e) => (i,some (b i ^^ e))

theorem exchange_involution (b : I → Bool) : Function.Involutive (exchange b) := by
  rintro ⟨i,_ | e⟩
  · rfl
  simp only [exchange]
  cases b i <;> cases e <;> rfl

theorem ideal_volume {u v w : V} (pair : Cycle.Pair u v) (arm : Cycle.Ideal u v w) (r : ℝ) :
    (det u v (r • w))^2 = 2*r^2 := by
  rw [pow_two,HexagonOrbit.mixed_gram]
  simp only [real_inner_smul_left,real_inner_smul_right]
  simp only [real_inner_comm u v,
    real_inner_comm u w,real_inner_comm v w,real_inner_self_eq_norm_sq,
    pair.first,pair.second,pair.dot,arm.1,arm.2.1,arm.2.2]
  ring

def Methylene (E : Site I → Site I → Prop) (p : Site I → V) (i : I) :=
  ∃ j k e r w,
    E (carbon i) (carbon j) ∧ E (carbon i) (carbon k) ∧ E (carbon i) (i,some e) ∧
    Cycle.Pair (p (carbon j)-p (carbon i)) (p (carbon k)-p (carbon i)) ∧
    Cycle.Ideal (p (carbon j)-p (carbon i)) (p (carbon k)-p (carbon i)) w ∧
    0 < (r : ℝ) ∧ p (i,some e)-p (carbon i) = r • w

theorem methylene_rank {i : I} (arm : Methylene E p i) : StarRank E p (carbon i) := by
  obtain ⟨j,k,e,r,w,ij,ik,ie,pair,ideal,pos,eq⟩ := arm
  refine ⟨carbon i,carbon j,carbon k,(i,some e),?_,?_⟩
  · change det _ _ (p (i,some e)-p (carbon i)) ≠ 0
    rw [eq]
    have bound := ideal_volume pair ideal r
    intro zero
    rw [zero,zero_pow (by decide : 2 ≠ 0)] at bound
    exact (ne_of_lt (by positivity : 0 < 2*r^2)) bound
  intro z mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr ij
  · exact .inr ik
  exact .inr ie

/-- Even an arbitrary relabeling that fixes the carbons is covered. -/
theorem fixed_table {f : Site I → Site I} (fixed : ∀ i, f (carbon i) = carbon i)
    (sym : ∀ x y, E x y → E y x) (dom : Dominates E (carbons I))
    (conn : ConnectedOn E (carbons I)) (rank : ∀ i, StarRank E p (carbon i))
    (read : Reads3 E p (q ∘ f)) : table (p ∘ carbon) = table (q ∘ carbon) := by
  have complete := core_table sym dom conn (by rintro _ ⟨i,rfl⟩; exact rank i) read
  funext i j
  have e := congrFun (congrFun complete (carbon i)) (carbon j)
  simpa only [table,Function.comp_apply,fixed] using e

theorem global_table (sym : ∀ x y, E x y → E y x) (dom : Dominates E (carbons I))
    (conn : ConnectedOn E (carbons I)) (rank : ∀ i, StarRank E p (carbon i))
    (read : Reads3 E p (q ∘ exchange b)) : table (p ∘ carbon) = table (q ∘ carbon) :=
  fixed_table (fun _ => rfl) sym dom conn rank read

theorem methylene_global (sym : ∀ x y, E x y → E y x) (dom : Dominates E (carbons I))
    (conn : ConnectedOn E (carbons I)) (arms : ∀ i, Methylene E p i)
    (read : Reads3 E p (q ∘ exchange b)) : table (p ∘ carbon) = table (q ∘ carbon) :=
  global_table sym dom conn (fun i => methylene_rank (arms i)) read

assert_kernel_only exchange_involution
assert_kernel_only ideal_volume
assert_kernel_only methylene_rank
assert_kernel_only fixed_table
assert_kernel_only global_table
assert_kernel_only methylene_global

/-! ## The ideal eight-cycle -/

def Cyclic (E : Site Cycle.Label → Site Cycle.Label → Prop) :=
  (∀ i, E (carbon i) (carbon (i+1))) ∧ ∀ i e, E (carbon i) (i,some e)

def octet (f : Bool) (ρ : ℝ) : Site Cycle.Label → V
  | (i,none) => Cycle.point f i
  | (i,some e) =>
    Cycle.point f i + ρ • Cycle.ray (Cycle.left f i) (Cycle.right f i) e

variable {G : Site Cycle.Label → Site Cycle.Label → Prop} {ρ : ℝ}

theorem Cyclic.dominates (cycle : Cyclic G) : Dominates G (carbons Cycle.Label) := by
  rintro ⟨i,_|e⟩
  · exact ⟨_,⟨i,rfl⟩,.inl rfl⟩
  exact ⟨_,⟨i,rfl⟩,.inr (cycle.2 i e)⟩

theorem Cyclic.connected (cycle : Cyclic G) : ConnectedOn G (carbons Cycle.Label) := by
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  refine ⟨(j-i).val,fun t => carbon (i+Fin.ofNat 8 t),?_,fun _ _ => ⟨_,rfl⟩,by simp,?_⟩
  · intro t _
    have next : Fin.ofNat 8 t + 1 = Fin.ofNat 8 (t+1) := Fin.ofNat_add t (1 : Cycle.Label)
    dsimp only
    rw [← next,← add_assoc]
    exact cycle.1 _
  dsimp only
  rw [Fin.ofNat_val_eq_self,add_comm,sub_add_cancel]

theorem Cyclic.methylene (cycle : Cyclic G) (sym : ∀ x y, G x y → G y x)
    (pos : 0 < ρ) (f : Bool) (i : Cycle.Label) : Methylene G (octet f ρ) i := by
  have prev : G (carbon i) (carbon (i-1)) := by
    simpa only [sub_add_cancel] using sym _ _ (cycle.1 (i-1))
  have pair := Cycle.neighbors f i
  refine ⟨i+1,i-1,false,ρ,_,cycle.1 i,prev,cycle.2 i false,pair,
    Cycle.ray_ideal pair false,pos,?_⟩
  simp only [octet,carbon,add_sub_cancel_left]

/-- The opposition distance changes even though every carbon pair
within three bonds agrees. No consistent relabeling of the remaining
atoms can make all three-hop readings agree. -/
theorem no_fixed_match (sym : ∀ x y, G x y → G y x) (cycle : Cyclic G) (pos : 0 < ρ)
    (f : Site Cycle.Label → Site Cycle.Label) (fixed : ∀ i, f (carbon i) = carbon i) :
    ¬ Reads3 G (octet false ρ) (octet true ρ ∘ f) := by
  intro read
  have eq := fixed_table fixed sym cycle.dominates cycle.connected
    (fun i => methylene_rank (cycle.methylene sym pos false i)) read
  exact Cycle.changed.ne (congrFun (congrFun eq 0) 4)

theorem no_match (sym : ∀ x y, G x y → G y x) (cycle : Cyclic G) (pos : 0 < ρ)
    (b : Cycle.Label → Bool) :
    ¬ Reads3 G (octet false ρ) (octet true ρ ∘ exchange b) :=
  no_fixed_match sym cycle pos (exchange b) (fun _ => rfl)

assert_kernel_only Cyclic.dominates
assert_kernel_only Cyclic.connected
assert_kernel_only Cyclic.methylene
assert_kernel_only no_fixed_match
assert_kernel_only no_match
end
end TetraStereo.Combinatorics.UniversalStereo.Path.Decorated
