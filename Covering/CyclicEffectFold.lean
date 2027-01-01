module

public import Covering.CyclicEffects

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

namespace Kind
variable {X A B : Type} (D : Kind X)

def trees : Kind (Tree X) where
  allowed := everywhere D.allowed
  mul := Aligned D.mul
  alters a b := Sync (fun i j => D.alters j i) b a

def lists : Kind (List (Tree X)) where
  allowed l := ∀ t ∈ l, D.trees.allowed t
  mul := alignedList D.trees.mul
  alters a b := List.Forall₂ (fun i j => D.trees.alters j i) b a

theorem sync_seq {p : X → X → Prop} {a b l u} :
    Sync p (.node a l) (.node b u) ↔ p a b ∧ List.Forall₂ (Sync p) l u := by
  constructor
  · intro h
    cases h with
    | node e w k =>
      refine ⟨e,?_⟩
      clear e
      induction w with
      | nil => exact .nil
      | cons i w ih =>
        rw [List.forall_mem_cons] at k
        exact .cons k.1 (ih k.2)
  rintro ⟨m,k⟩
  have zip : ∃ w : List (Tree X × Tree X), w.map Prod.fst = l ∧ w.map Prod.snd=u ∧
      ∀ i ∈ w, Sync p i.1 i.2 := by
    induction k with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons k _ ih =>
      obtain ⟨w,rfl,rfl,h⟩ := ih
      exact ⟨(_,_)::w,rfl,rfl,List.forall_mem_cons.mpr ⟨k,h⟩⟩
  obtain ⟨w,rfl,rfl,e⟩ := zip
  exact .node m w e

theorem split_node : Splits D D.lists D.trees Tree.node := by
  constructor
  · rintro x l ⟨a,b⟩ ⟨c,d⟩
    exact ⟨fun h => ⟨a,c,b,d,(Codes.node_iff.mp h).1,(Codes.node_iff.mp h).2,rfl,rfl⟩,
      fun ⟨_,_,_,_,h,k,e,f⟩ => e.symm ▸ f.symm ▸ aligned_node h k⟩
  rintro x l ⟨a,b⟩
  constructor
  · intro m
    exact ⟨_,_,(sync_seq.mp m).1,(sync_seq.mp m).2,rfl⟩
  rintro ⟨_,_,h,k,e⟩
  rw [e]
  exact sync_seq.mpr ⟨h,k⟩

theorem split_cons : Splits D.trees D.lists D.lists List.cons := by
  constructor
  · intro x l u v
    constructor
    · intro h
      obtain ⟨a,b,c,d,e,f,g,k⟩ := cons_align h
      exact ⟨a,b,c,d,g,k,e,f⟩
    rintro ⟨_,_,_,_,h,k,rfl,rfl⟩
    exact push_align h k
  intro x l u
  constructor
  · intro h
    change List.Forall₂ (fun i j => D.trees.alters j i) u (x::l) at h
    cases h with
    | cons a b => exact ⟨_,_,a,b,rfl⟩
  rintro ⟨_,_,h,k,rfl⟩
  exact List.Forall₂.cons h k

def emptyEffect (b : B) : Effects B := (b,{(b,b)},{(b,b,b)},{b})

theorem at_empty (g : List (Tree X) → B) (b : B) (e : g []=b) :
    D.lists.Accurate g [] (emptyEffect b) := by
  subst b
  have m : D.lists.mul [] [] [] := ⟨[],rfl,rfl,rfl,by simp⟩
  refine ⟨rfl,?_,?_,?_⟩
  · intro a d
    simp only [emptyEffect,Finset.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl⟩
      exact ⟨_,_,m,rfl,rfl⟩
    rintro ⟨u,v,h,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := nil_align h
    exact ⟨rfl,rfl⟩
  · intro a d c
    simp only [emptyEffect,Finset.mem_singleton,Prod.mk.injEq]
    constructor
    · rintro ⟨rfl,rfl,rfl⟩
      exact ⟨_,_,_,⟨_,m,m⟩,rfl,rfl,rfl⟩
    rintro ⟨u,v,w,⟨z,h,k⟩,rfl,rfl,rfl⟩
    obtain ⟨rfl,rfl⟩ := nil_align h
    obtain ⟨rfl,rfl⟩ := nil_align k
    exact ⟨rfl,rfl,rfl⟩
  intro a
  rw [emptyEffect,Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨_,List.Forall₂.nil,rfl⟩
  rintro ⟨u,h,rfl⟩
  change List.Forall₂ _ u [] at h
  cases h
  rfl

end Kind
end Recognizer
end Cyclic
end Covering
