import TetraStereo.Gaussian.ScalarMetric
import TetraStereo.Gaussian.ScalarSyntax

/-!
# Graviterra — continuity of the operations used in the old diagram

All estimates take place on the distinguished labels. Images, inverse
images and intersections are nonexpanding for symmetric rank distance.
-/

noncomputable section
namespace Graviterra.ScalarTable

open Set Function ScalarWitness ScalarMeets ScalarTerms Cardinal
variable {V I J : Type} [AddCommGroup V] {κ : Cardinal.{0}} {S : Space V κ}
  {H : Ambient S} {P Q R A B : Set (I → V)}
  (T : Ranks H) [Fintype I] [Fintype J]

omit [Fintype I] in
theorem dist_symm (S : Space V κ) (P Q : Set (I → V)) : dist S P Q = dist S Q P := by
  unfold dist
  rw [inter_comm P Q,add_comm (S.G.d P)]

omit [Fintype I] in
theorem dist_self (S : Space V κ) (P : Set (I → V)) : dist S P P = 0 := by
  unfold dist
  rw [inter_self,two_mul,sub_self]

include T

theorem dist_nonneg (hp : H.alg.has P) (hq : H.alg.has Q) : 0 ≤ dist S P Q := by
  have h := H.alg.cap hp hq
  unfold dist
  linarith only [mono T h hp inter_subset_left,mono T h hq inter_subset_right]

theorem dist_zero (hp : H.alg.has P) (hq : H.alg.has Q) (h : dist S P Q ≤ 0) : P = Q := by
  have hi := H.alg.cap hp hq
  unfold dist at h
  have l := mono T hi hp inter_subset_left
  have r := mono T hi hq inter_subset_right
  have hl : P ∩ Q = P := by
    by_contra he
    linarith only [h,r,T.strict hi hp inter_subset_left he]
  have hr : P ∩ Q = Q := by
    by_contra he
    linarith only [h,l,T.strict hi hq inter_subset_right he]
  exact hl.symm.trans hr

theorem triangle (hp : H.alg.has P) (hq : H.alg.has Q) (hr : H.alg.has R) :
    dist S P R ≤ dist S P Q + dist S Q R := by
  have h := intersect_loss T hq hp hr
  rw [inter_comm Q P] at h
  unfold dist
  linarith only [h]

theorem inter_dist (hp : H.alg.has P) (hq : H.alg.has Q) (hr : H.alg.has R) :
    dist S (P ∩ R) (Q ∩ R) ≤ dist S P Q := by
  have e : P ∩ R ∩ (Q ∩ R) = P ∩ Q ∩ R := by ext; simp; grind
  have a := intersect_loss T hp (H.alg.cap hp hq) hr
  have b := intersect_loss T hq (H.alg.cap hp hq) hr
  rw [inter_eq_self_of_subset_right inter_subset_left] at a
  rw [inter_eq_self_of_subset_right inter_subset_right] at b
  unfold dist
  rw [e]
  linarith only [a,b]

theorem inter_both (hp : H.alg.has P) (hq : H.alg.has Q)
    (ha : H.alg.has A) (hb : H.alg.has B) :
    dist S (P ∩ Q) (A ∩ B) ≤ dist S P A + dist S Q B := by
  refine (triangle T (H.alg.cap hp hq) (H.alg.cap ha hq) (H.alg.cap ha hb)).trans ?_
  refine add_le_add (inter_dist T hp ha hq) ?_
  rw [inter_comm A Q,inter_comm A B]
  exact inter_dist T hq hb ha

theorem image_dist {f : (I → V) → (J → V)} (hf : H.alg.has (plot f))
    (hp : H.alg.has P) (hq : H.alg.has Q) : dist S (f '' P) (f '' Q) ≤ dist S P Q := by
  have hi := H.alg.cap hp hq
  have h := mono T (image_has hf hi) (H.alg.cap (image_has hf hp) (image_has hf hq))
    (image_inter_subset f P Q)
  have l := mono T (part_has hf hi) (part_has hf hp) (fun _ e => ⟨e.1.1,e.2⟩)
  have r := mono T (part_has hf hi) (part_has hf hq) (fun _ e => ⟨e.1.2,e.2⟩)
  unfold dist
  linarith only [nullity T hf hp,nullity T hf hq,nullity T hf hi,h,l,r]

omit T in
lemma pre_has {f : (I → V) → (J → V)} {Y : Set (J → V)} (hf : H.alg.has (plot f))
    (hy : H.alg.has Y) : H.alg.has (f ⁻¹' Y) := by
  have eq : f ⁻¹' Y = left (plot f ∩ {u | u ∘ Sum.inr ∈ Y}) := by
    ext v
    constructor
    · intro h
      exact ⟨Sum.elim v (f v),⟨rfl,h⟩,rfl⟩
    rintro ⟨u,⟨e,h⟩,rfl⟩
    change f (u ∘ Sum.inl) ∈ Y
    exact (show u ∘ Sum.inr = f (u ∘ Sum.inl) from e) ▸ h
  rw [eq]
  exact left_has (H.alg.cap hf (H.alg.pull Sum.inr hy))

theorem pre_dim {f : (I → V) → (J → V)} {Y : Set (J → V)} (hf : H.alg.has (plot f))
    (hy : H.alg.has Y) :
    S.G.d (f ⁻¹' Y) = S.G.d (Y ∩ f '' univ) + S.G.d (part f univ) := by
  have eq : part f (f ⁻¹' Y) = part f univ := by
    ext v
    exact ⟨fun h => ⟨mem_univ _,h.2⟩,fun h => ⟨show f v ∈ Y by rw [h.2]; exact H.zero hy,h.2⟩⟩
  have he : f '' (f ⁻¹' Y) = Y ∩ f '' univ := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ⟨hv,v,mem_univ _,rfl⟩
    rintro ⟨hy,v,_,rfl⟩
    exact ⟨v,hy,rfl⟩
  rw [nullity T hf (pre_has hf hy),eq,he]

theorem pre_dist {f : (I → V) → (J → V)} {Y Z : Set (J → V)}
    (hf : H.alg.has (plot f)) (hy : H.alg.has Y) (hz : H.alg.has Z) :
    dist S (f ⁻¹' Y) (f ⁻¹' Z) ≤ dist S Y Z := by
  have h := inter_dist T hy hz (image_has hf H.alg.full)
  unfold dist at *
  rw [← preimage_inter,pre_dim T hf hy,pre_dim T hf hz,pre_dim T hf (H.alg.cap hy hz)]
  rw [show Y ∩ f '' univ ∩ (Z ∩ f '' univ) = Y ∩ Z ∩ f '' univ by ext; simp; grind] at h
  linarith only [h]

omit T in
theorem sub_graph (D : Old V) (f : I → Option J) : D.has (plot (fun u => plug u 0 ∘ f)) := by
  let b (i : I) (x : Bool) : Option (J ⊕ I) :=
    if x then (f i).map Sum.inl else some (.inr i)
  have e : plot (V := V) (fun u => plug u 0 ∘ f) =
      {v : J ⊕ I → V | ∀ i, plug v 0 (b i false) = plug v 0 (b i true)} := by
    ext v
    simp only [plot,mem_setOf_eq,funext_iff,comp_apply]
    apply forall_congr'
    intro i
    cases h : f i <;> simp [h,b,plug]
  rw [e]
  exact D.all _ (fun i => D.sub (b i) D.diag)

theorem sub_dist (f : I → Option J) (hp : H.alg.has P) (hq : H.alg.has Q) :
    dist S (ScalarSyntax.sub f P) (ScalarSyntax.sub f Q) ≤ dist S P Q :=
  pre_dist T (sub_graph H.alg f) hp hq

omit T [Fintype I] in
lemma drop_eq (Y : Set (Option I → V)) :
    ScalarSyntax.drop Y = select some '' Y := by
  ext u
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨plug u v,hv,rfl⟩
  rintro ⟨w,hw,rfl⟩
  have e : plug (select some w) (w none) = w := by funext i; cases i <;> rfl
  exact ⟨w none,by rwa [e]⟩

theorem drop_dist {Y Z : Set (Option I → V)} (hy : H.alg.has Y) (hz : H.alg.has Z) :
    dist S (ScalarSyntax.drop Y) (ScalarSyntax.drop Z) ≤ dist S Y Z := by
  rw [drop_eq,drop_eq]
  exact image_dist T (select_has H.alg some) hy hz

#print axioms triangle
#print axioms inter_both
#print axioms image_dist
#print axioms pre_dist
#print axioms sub_dist
#print axioms drop_dist

end Graviterra.ScalarTable
end
