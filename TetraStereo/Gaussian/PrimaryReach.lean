import TetraStereo.Gaussian.PrimaryChain

/-!
# Graviterra — independent rows and the remaining image

On any restricted space Z with AZ contained in JZ, the first n rows of
a companion pencil on n+1 copies cover n independent copies of JZ. The
last row, with those n rows fixed at zero, contains JW for every earlier
sum W of coprime chain spaces. These are actual subspace statements.
-/

noncomputable section
namespace Graviterra.Primary.Chain
open Polynomial LinearMap Companion

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {A J : V →ₗ[K] W} {p q : K[X]} {n m : ℕ}
  {U Z : Submodule K V}

def removeLast (K W : Type*) [Field K] [AddCommGroup W] [Module K W] (n : ℕ) :
    Vec n W →ₗ[K] (Fin n → W) :=
  LinearMap.pi fun i => LinearMap.proj i.castSucc

def lastSpace (H : Submodule K (Vec n W)) : Submodule K W :=
  (H ⊓ ker (removeLast K W n)).map (LinearMap.proj (Fin.last n))

def image (A J : V →ₗ[K] W) (U : Submodule K V) (p : K[X]) (n : ℕ) :=
  (box U n).map (pencil A J p n)

def Invariant (A J : V →ₗ[K] W) (U : Submodule K V) : Prop := U.map A ≤ U.map J

def Supplies (A J : V →ₗ[K] W) (U : Submodule K V) (p : K[X]) (n : ℕ) : Prop :=
  ∀ x ∈ U, Last A J U p n (J x)

theorem invariant_sup {Z : Submodule K V} (hU : Invariant A J U) (hZ : Invariant A J Z) :
    Invariant A J (U ⊔ Z) := by
  rw [Invariant,Submodule.map_sup,Submodule.map_sup]
  exact sup_le_sup hU hZ

theorem supplies_bot : Supplies A J ⊥ p n := by
  intro x hx
  have ex : x = 0 := hx
  rw [ex, map_zero]
  exact ⟨0,Submodule.zero_mem _,by simp,by simp⟩

theorem supplies_sup (hU : Supplies A J U p n) (hZ : Supplies A J Z p n) :
    Supplies A J (U ⊔ Z) p n := by
  intro x hx
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨a,ha,ea,la⟩ := hU u hu
  obtain ⟨b,hb,eb,lb⟩ := hZ z hz
  exact ⟨a+b,Submodule.add_mem _ (box_mono le_sup_left n ha) (box_mono le_sup_right n hb),
    fun i hi => by rw [map_add,Pi.add_apply,ea i hi,eb i hi,zero_add],
    by rw [map_add,Pi.add_apply,la,lb,map_add]⟩

theorem last_le (h : Supplies A J U p n) (le : U ≤ Z) :
    U.map J ≤ lastSpace (image A J Z p n) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨a,ha,ea,la⟩ := h x hx
  refine ⟨_,⟨⟨a,box_mono le n ha,rfl⟩,mem_ker.mpr ?_⟩,la⟩
  exact funext fun i => ea i.castSucc i.isLt

theorem image_le (h : Invariant A J Z) (q : K[X]) (n : ℕ) :
    image A J Z q n ≤ box (Z.map J) n := by
  rintro _ ⟨x,hx,rfl⟩
  apply mem_box.mpr
  intro i
  rw [pencil_entry]
  exact (Z.map J).sub_mem (h (Submodule.mem_map_of_mem (mem_box.mp hx i)))
    (Submodule.mem_map_of_mem (mem_box.mp (shift_in hx q) i))

theorem prefixes (h : Invariant A J Z) (q : K[X]) (n : ℕ) :
    Submodule.pi Set.univ (fun _ : Fin n => Z.map J) ≤
      (image A J Z q n).map (removeLast K W n) := by
  intro y hy
  have gy (i : ℕ) : (if hi : i < n then y ⟨i,hi⟩ else 0) ∈ Z.map J := by
    split
    · exact Submodule.mem_pi.mp hy _ (Set.mem_univ _)
    exact Submodule.zero_mem _
  have sel (w : W) : ∃ v : V, v ∈ Z ∧ (w ∈ Z.map J → J v = w) := by
    by_cases hw : w ∈ Z.map J
    · obtain ⟨v,hv,rfl⟩ := hw
      exact ⟨v,hv,fun _ => rfl⟩
    exact ⟨0,Z.zero_mem,fun ht => (hw ht).elim⟩
  choose lift hl he using sel
  let f : ℕ → V := Nat.rec 0
    (fun i x => lift (A x - (if hi : i < n then y ⟨i,hi⟩ else 0)))
  have hf (i : ℕ) : f i ∈ Z := by
    cases i with
    | zero => exact Z.zero_mem
    | succ i => exact hl _
  let x : Vec n V := fun i => f i.val
  refine ⟨_,⟨x,mem_box.mpr (fun i => hf _),rfl⟩,?_⟩
  funext i
  change pencil A J q n x i.castSucc = y i
  rw [pencil_entry,shift_early _ _ _ i.isLt]
  have hs := he _ ((Z.map J).sub_mem (h (Submodule.mem_map_of_mem (hf i.val))) (gy i.val))
  change A (f i.val) - J (f (i.val+1)) = y i
  have eq : J (f (i.val+1)) = A (f i.val) - y i := by
    change J (f (i.val+1)) = A (f i.val) - (if hi : i.val < n then y ⟨i.val,hi⟩ else 0) at hs
    simpa only [dif_pos i.isLt] using hs
  rw [eq,sub_sub_cancel]

end Graviterra.Primary.Chain

#print axioms Graviterra.Primary.Chain.prefixes
#print axioms Graviterra.Primary.Chain.image_le
#print axioms Graviterra.Primary.Chain.last_le
