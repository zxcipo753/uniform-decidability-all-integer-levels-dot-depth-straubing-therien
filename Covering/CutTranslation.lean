module

public import Covering.Padding

@[expose] public section
open Set
namespace Covering
namespace Free
namespace Pads
variable {A G P : Type} (D : Pads A G P) {U V : Set (List A)}
  {C : LanguageFamily (Edge G P)}

theorem pre_iff (h : ∀ i, stableGap U (D.pad i)) {s t w} (p : path s t w) (x y) :
    x++D.decode s t w++y ∈ U ↔ x++D.pre s w++y ∈ U := by
  obtain ⟨z,e⟩ := D.suffix_pad p
  simpa only [decode,e,List.append_assoc] using h t (x++z) y

theorem post_iff (h : ∀ i, stableGap U (D.pad i)) {s t w} (p : path s t w) (x y) :
    x++D.decode s t w++y ∈ U ↔ x++D.post w t++y ∈ U := by
  obtain ⟨z,e⟩ := D.prefix_pad p
  have eq : D.decode s t w=D.pad s++D.post w t := List.append_assoc _ _ _
  simpa only [eq,e,List.append_assoc] using h s x (z++y)

def splitIn (s t : Option G) (x y : List A) (U V : Set (List A)) (a : A)
    (w : List (Edge G P)) :=
  (∃ i : CutsAt (x++D.pad s) a, i.val.1 ∈ U ∧ i.val.2++D.post w t++y ∈ V) ∨
  (∃ i : CutsAt (D.pad t++y) a, x++D.pre s w++i.val.1 ∈ U ∧ i.val.2 ∈ V) ∨
  (∃ b, ∃ i : CutsAt (D.block b) a, ∃ l r, w=l++b::r ∧
    x++D.pre s l++i.val.1 ∈ U ∧ i.val.2++D.post r t++y ∈ V)

theorem split_iff (s t : Option G) (x y : List A) (a : A) (w : List (Edge G P)) :
    D.splitIn s t x y U V a w ↔ x++D.decode s t w++y ∈ marked U a V := by
  have eq : x++D.decode s t w++y =
      (x++D.pad s)++(w.flatMap D.block++(D.pad t++y)) := by simp [decode,pre]
  rw [eq]
  constructor
  · rintro (⟨⟨⟨u,v⟩,h⟩,hu,hv⟩|⟨⟨⟨u,v⟩,h⟩,hu,hv⟩|⟨b,⟨⟨u,v⟩,h⟩,l,r,rfl,hu,hv⟩)
    · change x++D.pad s=u++a::v at h
      exact ⟨u,v++D.post w t++y,by simp [h,post],hu,hv⟩
    · change D.pad t++y=u++a::v at h
      exact ⟨x++D.pre s w++u,v,by rw [h]; simp [pre],hu,hv⟩
    change D.block b=u++a::v at h
    exact ⟨x++D.pre s l++u,v++D.post r t++y,by
      rw [List.flatMap_append,List.flatMap_cons,h]; simp [pre,post],hu,hv⟩
  rintro ⟨u,v,h,hu,hv⟩
  rcases locate_cut h with ⟨j,e,rfl⟩|⟨i,rfl,g⟩
  · exact Or.inl ⟨⟨(u,j),e⟩,hu,by simpa [post] using hv⟩
  rcases locate_cut g with ⟨j,e,rfl⟩|⟨l,rfl,k⟩
  · obtain ⟨l,b,r,rfl,u,z,hb,rfl,rfl⟩ := flat_cut _ e
    exact Or.inr (Or.inr ⟨b,⟨(u,z),hb⟩,l,r,rfl,by simpa [pre] using hu,by simpa [post] using hv⟩)
  exact Or.inr (Or.inl ⟨⟨(l,v),k⟩,by simpa [pre] using hu,hv⟩)

variable [Finite A] [Finite G] [Finite P]
set_option maxHeartbeats 700000
theorem copy_mark (a : A)
    (fu : D.Copy {L | Polynomial C L} U) (fv : D.Copy {L | Polynomial C L} V)
    (hu : ∀ i, stableGap U (D.pad i)) (hv : ∀ i, stableGap V (D.pad i)) :
    D.Copy {L | Polynomial C L} (marked U a V) := by
  classical
  intro s t x y
  choose F hF eF using fu
  choose H hH eH using fv
  let I := {i : CutsAt (x++D.pad s) a // i.val.1 ∈ U}
  let J := {i : CutsAt (D.pad t++y) a // i.val.2 ∈ V}
  let K := Σ b, CutsAt (D.block b) a
  let L (i : I) := H s t i.val.val.2 y
  let R (i : J) := F s t x i.val.val.1
  let T (i : K) := marked (F s i.1.1 x i.2.val.1) i.1 (H (some i.1.2.2) t i.2.val.2 y)
  refine ⟨(⋃ i, L i) ∪ ((⋃ i, R i) ∪ (⋃ i, T i)),
    Polynomial.union (pol_Union L (fun _ => hH _ _ _ _)) (.union
      (pol_Union R (fun _ => hF _ _ _ _)) (pol_Union T
        (fun _ => .mark _ (hF _ _ _ _) (hH _ _ _ _)))),?_⟩
  intro w hw
  rw [← split_iff,mem_union,mem_union,mem_iUnion,mem_iUnion,mem_iUnion]
  have left i j z u v (p : path i j z) :=
    (eF i j u v z p).trans (D.pre_iff hu p u v)
  have right i j z u v (p : path i j z) :=
    (eH i j u v z p).trans (D.post_iff hv p u v)
  constructor
  · rintro (⟨i,h⟩|⟨i,h⟩|⟨⟨b,i⟩,l,r,rfl,hl,hr⟩)
    · exact Or.inl ⟨i.val,i.property,(right _ _ _ _ _ hw).mp h⟩
    · exact Or.inr (Or.inl ⟨i.val,(left _ _ _ _ _ hw).mp h,i.property⟩)
    obtain ⟨p,q⟩ := path_mark.mp hw
    exact Or.inr (Or.inr ⟨b,i,l,r,rfl,(left _ _ _ _ _ p).mp hl,(right _ _ _ _ _ q).mp hr⟩)
  rintro (⟨i,h,k⟩|⟨i,h,k⟩|⟨b,i,l,r,rfl,hl,hr⟩)
  · exact Or.inl ⟨⟨i,h⟩,(right _ _ _ _ _ hw).mpr k⟩
  · exact Or.inr (Or.inl ⟨⟨i,k⟩,(left _ _ _ _ _ hw).mpr h⟩)
  obtain ⟨p,q⟩ := path_mark.mp hw
  exact Or.inr (Or.inr ⟨⟨b,i⟩,l,r,rfl,(left _ _ _ _ _ p).mpr hl,(right _ _ _ _ _ q).mpr hr⟩)

end Pads
end Free
end Covering
