module

public import Covering.GridEncoding

@[expose] public section
open Set
namespace Covering
namespace Grid
open Presentation

variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}

namespace Dictionary
variable (J : Dictionary M c n)

noncomputable def merge (a : Raw J.Y J.X.sort) (i : Fin (c n+1)) (E : Finset J.Term) :
    Raw (J.Y × Fin (c n+1)) (J.X.sort ⊕ J.Term) := by
  classical
  exact ((a.1,i),a.2.image Sum.inl ∪ E.image Sum.inr)

theorem merged (a b : Raw J.Y J.X.sort) (i j : Fin (c n+1)) (E F : Finset J.Term) :
    rawLe (separate J.X.rel J.rel) (J.merge a i E) (J.merge b j F) ↔
    rawLe J.X.rel a b ∧ i=j ∧ Presentation.dominates J.rel E F := by
  classical
  simp only [merge,rawLe,Prod.mk.injEq,Presentation.dominates,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨⟨e,k⟩,h⟩
    refine ⟨⟨e,?_⟩,k,?_⟩
    · intro x hx
      obtain ⟨_,⟨y,hy,rfl⟩|⟨y,hy,rfl⟩,m⟩ := h _ (.inl ⟨x,hx,rfl⟩)
      · exact ⟨y,hy,m⟩
      cases m
    intro x hx
    obtain ⟨_,⟨y,hy,rfl⟩|⟨y,hy,rfl⟩,m⟩ := h _ (.inr ⟨x,hx,rfl⟩)
    · cases m
    exact ⟨y,hy,m⟩
  rintro ⟨⟨e,k⟩,h,l⟩
  refine ⟨⟨e,h⟩,?_⟩
  rintro _ (⟨x,hx,rfl⟩|⟨x,hx,rfl⟩)
  · obtain ⟨y,hy,m⟩ := k x hx
    exact ⟨_,.inl ⟨y,hy,rfl⟩,m⟩
  obtain ⟨y,hy,m⟩ := l x hx
  exact ⟨_,.inr ⟨y,hy,rfl⟩,m⟩

noncomputable def grow : Dictionary M c (n+1) where
  X := ⟨J.X.sort ⊕ J.Term,separate J.X.rel J.rel,inferInstance,
    sum_wqo J.X.wqo (template_wqo J.X.wqo)⟩
  Y := J.Y × Fin (c n+1)
  fin := inferInstance
  ne := inferInstance
  ideals := lower_sum J.ideals (lower_step J.X.wqo J.ideals)
  code w a := J.merge (J.code w ⟨a.tag.1,a.data.1⟩) a.tag.2 (J.record (w := w) a.data.2)
  test := by
    intro w a b
    refine (J.merged _ _ _ _ _ _).trans ?_
    rw [J.test,J.record_test]
    constructor
    · rintro ⟨⟨e,k⟩,h,l⟩
      exact ⟨Prod.ext e h,k,l⟩
    rintro ⟨h,k,l⟩
    exact ⟨⟨congrArg Prod.fst h,k⟩,congrArg Prod.snd h,l⟩
  stable := by
    intro w v p a
    have m := J.stable p ⟨a.tag.1,a.data.1⟩
    have k := J.record_stable p a.data.2
    exact ⟨(J.merged _ _ _ _ _ _).mpr ⟨m.1,rfl,k.1⟩,
      (J.merged _ _ _ _ _ _).mpr ⟨m.2,rfl,k.2⟩⟩

noncomputable def all (M : Type) [Monoid M] [Finite M] (c : Sizes) :
    (n : ℕ) → Dictionary M c n
  | 0 => {
    X := ⟨Empty,Eq,inferInstance,Finite.wellQuasiOrdered _⟩
    Y := M
    fin := inferInstance
    ne := inferInstance
    ideals := by
      intro f
      exact ⟨0,1,by decide,fun {x} => Empty.elim x⟩
    code := fun _ a => (a.data,∅)
    test := by
      intro _ a b
      exact ⟨fun h => ⟨@Subsingleton.elim Unit _ a.tag b.tag,h.1⟩,fun h =>
        ⟨h.2,fun i hi => False.elim (Finset.notMem_empty i hi)⟩⟩
    stable := fun _ _ => ⟨refl_of (rawLe _) _,refl_of (rawLe _) _⟩ }
  | n+1 => (all M c n).grow

end Dictionary
end Grid
end Covering
