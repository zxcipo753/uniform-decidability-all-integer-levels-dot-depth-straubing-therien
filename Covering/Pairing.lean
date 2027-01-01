module

public import Covering.Positions

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {C D : Type}
abbrev Family (C : Type) := Bag (Bag C)

def demand [Preorder D] (π : C → D) (s : Set D) (b : Family C) :=
  s.Nonempty ∧ ∃ a ∈ b.val, ∀ i ∈ s, ∃ j ∈ a.val, i ≤ π j

structure Operation (C : Type) where
  matchesGrade : C → C → Prop
  times : C → C → C

namespace Operation
variable (op : Operation C)

def pairs (a b : Family C) (s : Finset C) :=
  ∃ x ∈ a.val, ∃ y ∈ b.val, s.Nonempty ∧
    ∀ i, i ∈ s ↔ ∃ j ∈ x.val, ∃ k ∈ y.val, op.matchesGrade j k ∧ op.times j k=i

def usable (a b : Family C) := ∃ s, op.pairs a b s

theorem product_exists (a b : Family C) (h : op.usable a b) :
    ∃ f : Family C, ∀ s : Bag C, s ∈ f.val ↔ op.pairs a b s.val := by
  classical
  let g (x y : Bag C) := ((x.val ×ˢ y.val).filter fun z => op.matchesGrade z.1 z.2).image
    (fun z => op.times z.1 z.2)
  have finite : {s : Bag C | op.pairs a b s.val}.Finite := by
    refine Finite.of_finite_image (f := Subtype.val)
      ((finite_range (fun i : ↥a.val × ↥b.val => g i.1.val i.2.val)).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨s,⟨x,hx,y,hy,_,hs⟩,rfl⟩
    refine ⟨(⟨x,hx⟩,⟨y,hy⟩),?_⟩
    ext i
    simp only [g,Finset.mem_image,Finset.mem_filter,Finset.mem_product,Prod.exists,hs]
    exact ⟨fun ⟨j,k,⟨⟨m,n⟩,e⟩,u⟩ => ⟨j,m,k,n,e,u⟩,fun ⟨j,m,k,n,e,u⟩ => ⟨j,k,⟨⟨m,n⟩,e⟩,u⟩⟩
  obtain ⟨s,hs⟩ := h
  have ne : s.Nonempty := by obtain ⟨_,_,_,_,m,_⟩ := hs; exact m
  exact ⟨⟨finite.toFinset,⟨s,ne⟩,finite.mem_toFinset.mpr hs⟩,fun _ => finite.mem_toFinset⟩

noncomputable def combine (a b : Family C) (h : op.usable a b) :=
  (op.product_exists a b h).choose

variable [Preorder D] (π : C → D) (prod : D → D → D → Prop)

structure Projection : Prop where
  commute : ∀ i j k, prod i (π j) (π k) ↔ op.matchesGrade j k ∧ i ≤ π (op.times j k)
  mono : ∀ {a b c x y}, prod a b c → b ≤ x → c ≤ y → prod a x y

variable (law : op.Projection π prod)
include law

theorem factors {a b : Family C} {s : Set D} (h : op.usable a b)
    (ok : demand π s (op.combine a b h)) :
    s.Nonempty ∧ ∃ t u, demand π t a ∧ demand π u b ∧
      ∀ i ∈ s, ∃ j ∈ t, ∃ k ∈ u, prod i j k := by
  obtain ⟨hn,v,hv,le⟩ := ok
  obtain ⟨x,hx,y,hy,_,mul⟩ := ((op.product_exists a b h).choose_spec v).mp hv
  have own (w : Family C) (z : Bag C) (hz : z ∈ w.val) : demand π (π '' z.val) w :=
    ⟨(Finset.coe_nonempty.mpr z.property).image _,z,hz,by
      rintro _ ⟨i,hi,rfl⟩; exact ⟨i,hi,le_rfl⟩⟩
  refine ⟨hn,_,_,own _ _ hx,own _ _ hy,?_⟩
  intro i hi
  obtain ⟨l,hl,e⟩ := le i hi
  obtain ⟨j,hj,k,hk,g,rfl⟩ := (mul l).mp hl
  exact ⟨_,⟨j,hj,rfl⟩,_,⟨k,hk,rfl⟩,(law.commute i j k).mpr ⟨g,e⟩⟩

theorem join {a b : Family C} {s t u : Set D} (hn : s.Nonempty)
    (ha : demand π t a) (hb : demand π u b) (h : ∀ i ∈ s, ∃ j ∈ t, ∃ k ∈ u, prod i j k) :
    ∃ e : op.usable a b, demand π s (op.combine a b e) := by
  classical
  obtain ⟨_,x,hx,fx⟩ := ha
  obtain ⟨_,y,hy,fy⟩ := hb
  let q := ((x.val ×ˢ y.val).filter fun z => op.matchesGrade z.1 z.2).image
    (fun z => op.times z.1 z.2)
  have mem (l) : l ∈ q ↔ ∃ j ∈ x.val, ∃ k ∈ y.val, op.matchesGrade j k ∧ op.times j k=l := by
    simp only [q,Finset.mem_image,Finset.mem_filter,Finset.mem_product,Prod.exists]
    exact ⟨fun ⟨j,k,⟨⟨m,n⟩,e⟩,w⟩ => ⟨j,m,k,n,e,w⟩,fun ⟨j,m,k,n,e,w⟩ => ⟨j,k,⟨⟨m,n⟩,e⟩,w⟩⟩
  have liftQ (i) (hi : i ∈ s) : ∃ l ∈ q, i ≤ π l := by
    obtain ⟨j,hj,k,hk,m⟩ := h _ hi
    obtain ⟨v,hv,e⟩ := fx _ hj
    obtain ⟨w,hw,d⟩ := fy _ hk
    obtain ⟨g,le⟩ := (law.commute i v w).mp (law.mono m e d)
    exact ⟨_,(mem _).mpr ⟨v,hv,w,hw,g,rfl⟩,le⟩
  obtain ⟨i,hi⟩ := hn
  obtain ⟨l,hl,_⟩ := liftQ i hi
  have pairs : op.pairs a b q := ⟨x,hx,y,hy,⟨l,hl⟩,mem⟩
  have e : op.usable a b := ⟨q,pairs⟩
  exact ⟨e,⟨i,hi⟩,⟨q,l,hl⟩,((op.product_exists a b e).choose_spec _).mpr pairs,liftQ⟩

end Operation
end Presentation
end Covering
