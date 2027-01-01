module

public import Covering.Descriptions

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {X Y : Type} {r : X → X → Prop} {s : Y → Y → Prop}

def separate (r : X → X → Prop) (s : Y → Y → Prop) : X ⊕ Y → X ⊕ Y → Prop
  | .inl x,.inl y => r x y
  | .inr x,.inr y => s x y
  | _,_ => False

instance [IsPreorder X r] [IsPreorder Y s] : IsPreorder (X ⊕ Y) (separate r s) where
  refl x := by cases x; exact refl_of r _; exact refl_of s _
  trans a b c := by
    cases a <;> cases b <;> cases c <;> simp only [separate,false_implies,implies_true]
    · exact trans_of r
    · exact trans_of s

theorem sum_wqo (h : WellQuasiOrdered r) (k : WellQuasiOrdered s) :
    WellQuasiOrdered (separate r s) := by
  rw [← partiallyWellOrderedOn_univ_iff]
  have l : (range (Sum.inl : X → X ⊕ Y)).PartiallyWellOrderedOn (separate r s) := by
    rw [partiallyWellOrderedOn_iff_exists_lt]
    intro f hf
    choose g hg using hf
    obtain ⟨i,j,m,e⟩ := h g
    exact ⟨i,j,m,by rw [← hg,← hg]; exact e⟩
  have u : (range (Sum.inr : Y → X ⊕ Y)).PartiallyWellOrderedOn (separate r s) := by
    rw [partiallyWellOrderedOn_iff_exists_lt]
    intro f hf
    choose g hg using hf
    obtain ⟨i,j,m,e⟩ := k g
    exact ⟨i,j,m,by rw [← hg,← hg]; exact e⟩
  refine (l.union u).mono ?_
  rintro (x|y) _
  · exact Or.inl ⟨x,rfl⟩
  exact Or.inr ⟨y,rfl⟩

structure Domain where
  sort : Type
  rel : sort → sort → Prop
  pre : IsPreorder sort rel
  wqo : WellQuasiOrdered rel

attribute [instance] Domain.pre

/-- A tag set at each height is numbered by the size of the finite
label and grade-vector product. The left summand retains all older sorts. -/
def domain : List ℕ → Domain
  | [] => ⟨Empty,Eq,inferInstance,Finite.wellQuasiOrdered _⟩
  | m::l =>
    let d := domain l
    ⟨d.sort ⊕ TemplateAt (Fin m) d.sort,separate d.rel (templateLe d.rel),inferInstance,
      sum_wqo d.wqo (template_wqo d.wqo)⟩

def written : (l : List ℕ) → Set (domain l).sort → Prop
  | [], S => S = ∅
  | m::l, S =>
    written l (Sum.inl ⁻¹' S) ∧
    ∃ P : Forest (Fin m) (domain l).sort (domain l).rel, Sum.inr ⁻¹' S = language permits P ∧
      ∀ t ∈ P, ∀ u ∈ t.pieces, ∀ a ∈ u.root.val, ∀ c ∈ a.val, written l c.data

theorem finite_descriptions (l) (S : Set (domain l).sort) (lo : lower (domain l).rel S) :
    written l S := by
  induction l with
  | nil =>
    rw [written]
    ext x
    exact Empty.elim x
  | cons m l ih =>
    rw [written]
    let d := domain l
    have old : lower d.rel (Sum.inl ⁻¹' S) := fun {a b} k =>
      lo (x := Sum.inl a) (y := Sum.inl b) k
    have new : lower (templateLe (M := Fin m) d.rel) (Sum.inr ⁻¹' S) := fun {a b} k =>
      lo (x := Sum.inr a) (y := Sum.inr b) k
    obtain ⟨P,hP⟩ := presentation d.wqo _ new
    exact ⟨ih _ old,P,hP,fun _ _ _ _ _ _ c _ => ih _ c.lower⟩

theorem recursive_presentation (l : List ℕ) (m : ℕ)
    (S : Set (TemplateAt (Fin m) (domain l).sort))
    (lo : lower (templateLe (domain l).rel) S) :
    ∃ P : Forest (Fin m) (domain l).sort (domain l).rel, S = language permits P ∧
      ∀ t ∈ P, ∀ u ∈ t.pieces, ∀ a ∈ u.root.val, ∀ c ∈ a.val, written l c.data := by
  obtain ⟨P,hP⟩ := presentation (domain l).wqo _ lo
  exact ⟨P,hP,fun _ _ _ _ _ _ c _ => finite_descriptions l _ c.lower⟩

end Presentation
end Covering
