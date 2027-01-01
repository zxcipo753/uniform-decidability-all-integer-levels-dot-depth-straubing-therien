module

public import Covering.CyclicCodeGrid

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

/-- Observations of an input, its binary and ternary factorizations,
and permitted changes. Coupled outputs are stored as whole tuples. -/
abbrev Effects (A : Type) := A × Finset (A × A) × Finset (A × A × A) × Finset A
structure Kind (X : Type) where
  allowed : X → Prop
  mul : X → X → X → Prop
  alters : X → X → Prop

namespace Kind
variable {X A B Y : Type} (D : Kind X)

def three (x a b c : X) := ∃ u, D.mul x u c ∧ D.mul u a b

def Accurate (f : X → A) (x : X) (i : Effects A) :=
  i.1 = f x ∧
  (∀ a b, (a,b) ∈ i.2.1 ↔ ∃ u v, D.mul x u v ∧ f u=a ∧ f v=b) ∧
  (∀ a b c, (a,b,c) ∈ i.2.2.1 ↔ ∃ u v w, D.three x u v w ∧ f u=a ∧ f v=b ∧ f w=c) ∧
  ∀ a, a ∈ i.2.2.2 ↔ ∃ u, D.alters x u ∧ f u=a

variable (E : Kind Y)
def coupled : Kind (X × Y) where
  allowed z := D.allowed z.1 ∧ E.allowed z.2
  mul z u v := D.mul z.1 u.1 v.1 ∧ E.mul z.2 u.2 v.2
  alters z u := D.alters z.1 u.1 ∧ E.alters z.2 u.2

theorem triple_pair (x a b c : X × Y) : (D.coupled E).three x a b c ↔
    D.three x.1 a.1 b.1 c.1 ∧ E.three x.2 a.2 b.2 c.2 := by
  constructor
  · rintro ⟨u,⟨h,g⟩,i,j⟩
    exact ⟨⟨_,h,i⟩,_,g,j⟩
  rintro ⟨⟨a,h,g⟩,⟨b,i,j⟩⟩
  exact ⟨(a,b),⟨h,i⟩,g,j⟩

variable {Z C : Type} (W : Kind Z) (m : X → Y → Z)

structure Splits : Prop where
  two : ∀ x y u v, W.mul (m x y) u v ↔
    ∃ a b c d, D.mul x a b ∧ E.mul y c d ∧ u=m a c ∧ v=m b d
  move : ∀ x y u, W.alters (m x y) u ↔
    ∃ a b, D.alters x a ∧ E.alters y b ∧ u=m a b

variable {D E W m}

theorem Splits.three (h : Splits D E W m) (x y a b c) : W.three (m x y) a b c ↔
    ∃ i j k r s t, D.three x i j k ∧ E.three y r s t ∧ a=m i r ∧ b=m j s ∧ c=m k t := by
  constructor
  · rintro ⟨u,d,f⟩
    obtain ⟨v,k,w,t,g,l,rfl,rfl⟩ := (h.two _ _ _ _).mp d
    obtain ⟨i,j,r,s,p,q,rfl,rfl⟩ := (h.two _ _ _ _).mp f
    exact ⟨i,j,k,r,s,t,⟨v,g,p⟩,⟨w,l,q⟩,rfl,rfl,rfl⟩
  rintro ⟨i,j,k,r,s,t,⟨v,g,p⟩,⟨w,l,q⟩,rfl,rfl,rfl⟩
  exact ⟨m v w,(h.two _ _ _ _).mpr ⟨v,k,w,t,g,l,rfl,rfl⟩,
    (h.two _ _ _ _).mpr ⟨i,j,r,s,p,q,rfl,rfl⟩⟩

variable [DecidableEq C]
def pairEffects (d : A → B → C) (a : Effects A) (b : Effects B) : Effects C :=
  (d a.1 b.1,(a.2.1 ×ˢ b.2.1).image (fun z => (d z.1.1 z.2.1,d z.1.2 z.2.2)),
   (a.2.2.1 ×ˢ b.2.2.1).image (fun z =>
    (d z.1.1 z.2.1,d z.1.2.1 z.2.2.1,d z.1.2.2 z.2.2.2)),
   (a.2.2.2 ×ˢ b.2.2.2).image fun z => d z.1 z.2)

theorem Splits.accurate (h : Splits D E W m)
    {f : X → A} {g : Y → B} {k : Z → C} (d : A → B → C)
    (eq : ∀ x y, k (m x y) = d (f x) (g y))
    {x y i j} (a : D.Accurate f x i) (b : E.Accurate g y j) :
    W.Accurate k (m x y) (pairEffects d i j) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (congrArg₂ d a.1 b.1).trans (eq x y).symm
  · intro u v
    simp only [pairEffects,Finset.mem_image,Finset.mem_product,Prod.exists,Prod.mk.injEq,a.2.1,b.2.1]
    constructor
    · rintro ⟨_,_,_,_,⟨⟨p,q,l,rfl,rfl⟩,⟨s,t,r,rfl,rfl⟩⟩,rfl,rfl⟩
      exact ⟨_,_,(h.two _ _ _ _).mpr ⟨p,q,s,t,l,r,rfl,rfl⟩,eq _ _,eq _ _⟩
    rintro ⟨_,_,l,rfl,rfl⟩
    obtain ⟨p,q,s,t,e,r,rfl,rfl⟩ := (h.two _ _ _ _).mp l
    exact ⟨_,_,_,_,⟨⟨p,q,e,rfl,rfl⟩,⟨s,t,r,rfl,rfl⟩⟩,(eq _ _).symm,(eq _ _).symm⟩
  · intro u v w
    simp only [pairEffects,Finset.mem_image,Finset.mem_product,Prod.exists,Prod.mk.injEq,a.2.2.1,b.2.2.1]
    constructor
    · rintro ⟨_,_,_,_,_,_,⟨⟨p,q,r,l,rfl,rfl,rfl⟩,⟨s,t,z,e,rfl,rfl,rfl⟩⟩,rfl,rfl,rfl⟩
      exact ⟨_,_,_,(h.three _ _ _ _ _).mpr ⟨p,q,r,s,t,z,l,e,rfl,rfl,rfl⟩,eq _ _,eq _ _,eq _ _⟩
    rintro ⟨_,_,_,l,rfl,rfl,rfl⟩
    obtain ⟨p,q,r,s,t,z,e,m,rfl,rfl,rfl⟩ := (h.three _ _ _ _ _).mp l
    exact ⟨_,_,_,_,_,_,⟨⟨p,q,r,e,rfl,rfl,rfl⟩,⟨s,t,z,m,rfl,rfl,rfl⟩⟩,
      (eq _ _).symm,(eq _ _).symm,(eq _ _).symm⟩
  intro u
  simp only [pairEffects,Finset.mem_image,Finset.mem_product,Prod.exists,a.2.2.2,b.2.2.2]
  constructor
  · rintro ⟨_,_,⟨⟨p,l,rfl⟩,⟨q,e,rfl⟩⟩,rfl⟩
    exact ⟨_,(h.move _ _ _).mpr ⟨_,_,l,e,rfl⟩,eq _ _⟩
  rintro ⟨_,e,rfl⟩
  obtain ⟨p,q,l,v,rfl⟩ := (h.move _ _ _).mp e
  exact ⟨_,_,⟨⟨_,l,rfl⟩,⟨_,v,rfl⟩⟩,(eq _ _).symm⟩

end Kind
end Recognizer
end Cyclic
end Covering
