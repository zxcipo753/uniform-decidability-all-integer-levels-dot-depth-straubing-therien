module

public import Covering.GridAlgebra

@[expose] public section
open Set
namespace Covering
namespace Grid
open Presentation

variable {S : Sorts} {K : ℕ}

namespace Scene

def trees (E : D S K) : Scene S where
  X := Test S
  F := {
    rel := fun x y => y ∈ x.pieces
    refl := piece_self
    trans := fun h k => (piece_below h).1 k
    allows := fun x a => ∃ b ∈ x.root, a ≤ b
  }
  start := E.val
  lower := fun ⟨b,h,k⟩ m => ⟨b,h,m.trans k⟩

theorem to_tree (E : D S K) (t : Test S) (x : Test S) (h : (trees E).marks.above x t) :
    Weak Presentation.weight t x := by
  revert x
  apply Tree.pieces_induction (P := fun u => ∀ x : Test S, (trees E).marks.above x u →
    Weak Presentation.weight u x) t
  intro a l _ ih x ht
  erw [Frame.above] at ht
  obtain ⟨y,m,h,k⟩ := ht
  apply piece_skip m
  have w : Presentation.weight a y.root := h.2
  have p (u) (hu : u ∈ l) := ih u hu y (k u hu)
  cases y
  exact .hit w p

theorem own (E : D S K) (t : Test S) (h : everywhere Set.Nonempty t) :
    (trees E).marks.above t t := by
  revert h
  apply Tree.pieces_induction (P := fun u => everywhere Set.Nonempty u →
    (trees E).marks.above u u) t
  intro a l _ ih h
  rw [everywhere_node] at h
  erw [Frame.above]
  refine ⟨_,(trees E).marks.refl _,⟨h.1,fun i hi => ⟨i,hi,le_rfl⟩⟩,?_⟩
  intro u hu
  apply (trees E).marks.down _ (ih u hu (h.2 u hu))
  change u ∈ (Tree.node a l).pieces
  rw [Tree.pieces]
  exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨u,hu,piece_self _⟩)

theorem represent (E : D S K) : (trees E).read K = E := by
  apply Subtype.ext
  ext t
  constructor
  · rintro ⟨sz,x,hx,k⟩
    exact E.property.2 x hx _ sz ((trees E).inhabited_nodes k) (to_tree E t x k)
  intro h
  exact ⟨(E.property.1 t h).1,t,h,own E t (E.property.1 t h).2⟩

def units (S : Sorts) : Scene S where
  X := Unit
  F := ⟨Eq,fun _ => rfl,Eq.trans,fun _ a => a.data ≤ 1⟩
  start := univ
  lower := fun h k => k.2.trans h

variable (P Q R : Scene S)

theorem assoc (K) : ((P.pair Q).pair R).read K = (P.pair (Q.pair R)).read K := by
  apply le_antisymm
  · refine sim _ _ _ (fun x => (x.1.1,x.1.2,x.2))
      (fun _ m => ⟨m.1.1,m.1.2,m.2⟩) (fun m => ⟨m.1.1,m.1.2,m.2⟩) ?_
    rintro x a ⟨p,r,⟨i,j,hi,hj,hp⟩,hr,h⟩
    exact ⟨i,j*r,hi,⟨j,r,hj,hr,le_rfl⟩,by rw [← mul_assoc]; exact h.trans (S.mono hp le_rfl)⟩
  refine sim _ _ _ (fun x => ((x.1,x.2.1),x.2.2))
    (fun _ m => ⟨⟨m.1,m.2.1⟩,m.2.2⟩) (fun m => ⟨⟨m.1,m.2.1⟩,m.2.2⟩) ?_
  rintro x a ⟨i,p,hi,⟨j,r,hj,hr,hp⟩,h⟩
  exact ⟨i*j,r,⟨i,j,hi,hj,le_rfl⟩,hr,by rw [mul_assoc]; exact h.trans (S.mono le_rfl hp)⟩

theorem unit_left (K) : ((units S).pair P).read K = P.read K := by
  apply le_antisymm
  · refine sim _ _ _ Prod.snd (fun _ h => h.2) (fun h => h.2) ?_
    rintro x a ⟨i,j,hi,hj,h⟩
    apply P.lower hj
    exact ⟨rfl,(h.trans (S.mono hi le_rfl)).trans_eq (one_mul j)⟩
  exact sim _ _ _ (fun x => ((),x)) (fun _ h => ⟨mem_univ _,h⟩) (fun h => ⟨rfl,h⟩)
    (fun {x a} h => ⟨1,a.data,le_rfl,h,(one_mul _).ge⟩)

theorem unit_right (K) : (P.pair (units S)).read K = P.read K := by
  apply le_antisymm
  · refine sim _ _ _ Prod.fst (fun _ h => h.1) (fun h => h.1) ?_
    rintro x a ⟨i,j,hi,hj,h⟩
    apply P.lower hi
    exact ⟨rfl,(h.trans (S.mono le_rfl hj)).trans_eq (mul_one i)⟩
  exact sim _ _ _ (fun x => (x,())) (fun _ h => ⟨h,mem_univ _⟩) (fun h => ⟨h,rfl⟩)
    (fun {x a} h => ⟨a.data,1,h,le_rfl,(mul_one _).ge⟩)

end Scene

open Scene

instance : Mul (D S K) := ⟨fun L R => ((trees L).pair (trees R)).read K⟩
instance : One (D S K) := ⟨(units S).read K⟩

theorem exact_product (L R : D S K) :
    (L*R).val = templateProduct times L.val R.val := by
  have e := (trees L).pair_eq (trees R) K
  rw [represent,represent] at e
  exact e

theorem read_product (P Q : Scene S) (K) :
    P.read K * Q.read K = (P.pair Q).read K :=
  Subtype.ext ((exact_product _ _).trans (P.pair_eq Q K).symm)

theorem product_mono {a b c d : D S K} (h : a ≤ b) (k : c ≤ d) : a*c ≤ b*d := by
  change (a*c).val ⊆ (b*d).val
  rw [exact_product,exact_product]
  rintro t ⟨u,hu,v,hv,m⟩
  exact ⟨u,h hu,v,k hv,m⟩

instance : Monoid (D S K) where
  mul_assoc a b c := by
    rw [← represent a,← represent b,← represent c,read_product,read_product,read_product,read_product,Scene.assoc]
  one_mul a := by
    change (units S).read K * a = a
    rw [← represent a,read_product,unit_left]
  mul_one a := by
    change a * (units S).read K = a
    rw [← represent a,read_product,unit_right]

def next (S : Sorts) (K G : ℕ) : Sorts where
  V := S.V × Fin (G+1)
  B := S.B × D S K
  grades := inferInstance
  fin := inferInstance
  mon := inferInstance
  ord := inferInstance
  mono := fun h k => ⟨S.mono h.1 k.1,product_mono h.2 k.2⟩

end Grid
end Covering
