module

public import Covering.Monomials

@[expose] public section
open Set
namespace Covering
namespace Free
variable {A : Type}

def pol (B : Tests (Word A)) : Tests (Word A) where
  sets := {U | IsClopen U ∧ ∀ x ∈ U, ∃ V, Monomial B V ∧ x ∈ V ∧ V ⊆ U}
  clopen _ h := h.1

def bool (B : Tests (Word A)) : Tests (Word A) where
  sets := {U | B.Boolean U}
  clopen _ h := B.bool_clopen h

variable {B : Tests (Word A)} {U V : Lang A}

theorem pol_gap_mem (h : U ∈ B.sets) : U ∈ (pol B).sets :=
  ⟨B.clopen _ h,fun _ hx => ⟨_,.gap h,hx,Subset.rfl⟩⟩

variable [Finite A]

theorem mono_mem (h : Monomial B U) : U ∈ (pol B).sets :=
  ⟨h.clopen,fun _ hx => ⟨_,h,hx,Subset.rfl⟩⟩

theorem pol_iff_finite_union :
    U ∈ (pol B).sets ↔ ∃ f : Finset (Lang A), (∀ V ∈ f, Monomial B V) ∧ U=⋃ V ∈ f, V := by
  classical
  constructor
  · rintro ⟨hc,h⟩
    let I := {V : Lang A // Monomial B V ∧ V ⊆ U}
    obtain ⟨f,hf⟩ := hc.isClosed.isCompact.elim_finite_subcover
      (fun i : I => i.val) (fun i => i.property.1.clopen.isOpen) fun x hx => by
        obtain ⟨V,hm,hv,hsub⟩ := h x hx
        exact mem_iUnion.mpr ⟨⟨V,hm,hsub⟩,hv⟩
    refine ⟨f.image Subtype.val,?_,Subset.antisymm ?_ ?_⟩
    · intro V hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact i.property.1
    · intro x hx
      obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp (hf hx)
      exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hi,hx⟩
    intro x hx
    obtain ⟨V,hv,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact i.property.2 hx
  rintro ⟨f,h,rfl⟩
  refine ⟨isClopen_biUnion_finset (fun V hv => (h V hv).clopen),?_⟩
  intro x hx
  obtain ⟨V,hv,hx⟩ := mem_iUnion₂.mp hx
  exact ⟨_,h V hv,hx,fun _ hy => mem_iUnion₂.mpr ⟨V,hv,hy⟩⟩

theorem pol_mark (a : A) (hu : U ∈ (pol B).sets) (hv : V ∈ (pol B).sets) :
    mark U a V ∈ (pol B).sets := by
  refine ⟨?_,?_⟩
  · rw [mark_eq]
    exact mul_clopen (mul_clopen hu.1 ⟨isClosed_singleton,isolated _⟩) hv.1
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨P,hp,hx',p⟩ := hu.2 _ hx
  obtain ⟨Q,hq,hy',q⟩ := hv.2 _ hy
  refine ⟨_,hp.join a hq,⟨x,hx',y,hy',rfl⟩,?_⟩
  rintro _ ⟨i,hi,j,hj,rfl⟩
  exact ⟨i,p hi,j,q hj,rfl⟩

theorem pol_gap (g : Gap B) : Gap (pol B) := by
  refine ⟨pol_gap_mem g.top,?_,?_⟩
  · intro U V hu hv
    refine ⟨hu.1.inter hv.1,?_⟩
    rintro x ⟨hx,hy⟩
    obtain ⟨P,hp,hx',p⟩ := hu.2 _ hx
    obtain ⟨Q,hq,hy',q⟩ := hv.2 _ hy
    obtain ⟨L,hl,h',k⟩ := Monomial.intersect g hp hq hx' hy'
    exact ⟨_,hl,h',k.trans (inter_subset_inter p q)⟩
  intro U x y hu h
  obtain ⟨V,hv,hx,sub⟩ := hu.2 _ h
  obtain ⟨P,Q,hp,hq,ha,hb,k⟩ := Monomial.split g hv hx
  exact ⟨_,mono_mem hp,_,mono_mem hq,ha,hb,k.trans sub⟩

theorem first_letter (y : Word A) : y=1 ∨ ∃ a : A, ∃ z, y=word [a]*z := by
  have hc : IsClosed {w : Word A | w=1 ∨ ∃ a : A, ∃ z, w=word [a]*z} := by
    apply IsClosed.union isClosed_singleton
    apply finite_closed_exists
    intro a
    apply closed_some
    exact isClosed_eq continuous_fst (continuous_const.mul continuous_snd)
  apply dense.induction_on (p := fun w => w=1 ∨ ∃ a : A, ∃ z, w=word [a]*z) y hc
  rintro (_|⟨a,l⟩)
  · exact Or.inl rfl
  exact Or.inr ⟨a,word l,rfl⟩

theorem pol_calc (g : Gap B) : (pol B).Calculus (words A) := by
  have k := pol_gap g
  refine ⟨k.top,fun _ h _ => k.inter h,?_,?_,?_⟩
  · intro U hu V hv
    refine ⟨mul_clopen hu.1 hv.1,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rcases first_letter y with rfl|⟨a,z,rfl⟩
    · rw [mul_one]
      obtain ⟨P,hp,hx,p⟩ := hu.2 x hx
      exact ⟨P,hp,hx,fun i hi => ⟨i,p hi,1,hy,mul_one _⟩⟩
    obtain ⟨T,_,N,hn,ha,hz,sub⟩ := k.split hv hy
    obtain ⟨P,hp,hx,p⟩ := hu.2 x hx
    obtain ⟨Q,hq,hz,q⟩ := hn.2 z hz
    refine ⟨_,hp.join a hq,⟨x,hx,z,hz,mul_assoc _ _ _⟩,?_⟩
    rintro _ ⟨u,hu',v,hv',rfl⟩
    exact ⟨u,p hu',_,sub ⟨_,ha,v,q hv',rfl⟩,(mul_assoc _ _ _).symm⟩
  · intro l U hu
    refine ⟨hu.1.preimage (continuous_const.mul continuous_id),?_⟩
    intro x hx
    obtain ⟨P,_,Q,hq,ha,hb,sub⟩ := k.split hu hx
    obtain ⟨L,hl,hx',p⟩ := hq.2 _ hb
    exact ⟨L,hl,hx',fun y hy => sub ⟨_,ha,y,p hy,rfl⟩⟩
  intro l U hu
  refine ⟨hu.1.preimage (continuous_id.mul continuous_const),?_⟩
  intro x hx
  obtain ⟨P,hp,Q,_,ha,hb,sub⟩ := k.split hu hx
  obtain ⟨L,hl,hx',p⟩ := hp.2 _ ha
  exact ⟨L,hl,hx',fun y hy => sub ⟨y,p hy,_,hb,rfl⟩⟩

theorem pol_laws (g : Gap B) : ProductLaws (pol B).compare :=
  Tests.comparison (pol_calc g)

theorem pol_simple (unit : {(1 : Word A)} ∈ B.sets) (x : Word A) (hx : atom (words A) x)
    (y : Word A) (h : (pol B).compare.rel x y) : y=x := by
  apply (pol B).only _ h
  obtain ⟨l,rfl,hl⟩ := hx
  rcases l with _|⟨a,_|⟨b,l⟩⟩
  · exact pol_gap_mem unit
  · have eq : {word [a]}=mark {1} a {1} := by
      ext w
      constructor
      · rintro rfl
        exact ⟨_,rfl,_,rfl,by simp⟩
      rintro ⟨_,rfl,_,rfl,rfl⟩
      simp
    change {word [a]} ∈ _
    rw [eq]
    exact mono_mem (.step a unit (.gap unit))
  simp at hl

end Free
end Covering
