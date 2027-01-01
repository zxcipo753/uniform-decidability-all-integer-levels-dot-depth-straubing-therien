module

public import Covering.CyclicEffectFold

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

namespace Kind

variable {X A B C : Type} (D : Kind X)

structure Exact (f : X → A) (s : Finset (Effects A)) : Prop where
  sound : ∀ a ∈ s, ∃ x, D.allowed x ∧ D.Accurate f x a
  complete : ∀ x, D.allowed x → ∃ a ∈ s, D.Accurate f x a

structure Fold (f : X → A) (g : Tree X → B) (z : List (Tree X) → C)
    (top : A → C → B) (push : B → C → C) (base : C) : Prop where
  node : ∀ x l, g (.node x l) = top (f x) (z l)
  cons : ∀ t l, z (t::l) = push (g t) (z l)
  empty : z [] = base

variable [DecidableEq B] [DecidableEq C] [Fintype C]
  (s : Finset (Effects A)) (top : A → C → B) (push : B → C → C) (base : C)

set_option synthInstance.maxSize 4096

def collect : Finset (Effects C) :=
  sweep s (pairEffects top) (pairEffects push) {emptyEffect base}

variable {s top push base D} {f : X → A} {g : Tree X → B} {z : List (Tree X) → C}
  (e : D.Exact f s) (h : Fold f g z top push base)

include e h
theorem forest_exact : D.lists.Exact z (collect s top push base) := by
  unfold collect
  rw [sweep_eq]
  let T := stage s (pairEffects top) (emptyEffect base) (pairEffects push)
  have more (j) (a b c) (m : a ∈ s) (l : b ∈ T j) (r : c ∈ T j) :
      pairEffects push (pairEffects top a b) c ∈ T (j+1) :=
    Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨_,m,Finset.mem_biUnion.mpr ⟨_,l,Finset.mem_image.mpr ⟨_,r,rfl⟩⟩⟩))
  constructor
  · have ok (j) (a) (m : a ∈ T j) : ∃ t, D.lists.allowed t ∧ D.lists.Accurate z t a := by
      induction j generalizing a with
      | zero =>
        rw [show a=emptyEffect base from Finset.mem_singleton.mp m]
        exact ⟨[],by simp [lists],D.at_empty z base h.empty⟩
      | succ j ih =>
        rcases Finset.mem_union.mp m with k|k
        · exact ih _ k
        obtain ⟨v,hv,p⟩ := Finset.mem_biUnion.mp k
        obtain ⟨i,hi,q⟩ := Finset.mem_biUnion.mp p
        obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp q
        obtain ⟨x,hx,ex⟩ := e.sound _ hv
        obtain ⟨l,hl,el⟩ := ih _ hi
        obtain ⟨r,hr,er⟩ := ih _ hb
        refine ⟨.node x l::r,List.forall_mem_cons.mpr ⟨?_,hr⟩,
          D.split_cons.accurate push h.cons (D.split_node.accurate top h.node ex el) er⟩
        change everywhere D.allowed (.node x l)
        rw [everywhere_node]
        exact ⟨hx,hl⟩
    exact ok _
  obtain ⟨i,hi,cl⟩ := stable s (pairEffects top) (emptyEffect base) (pairEffects push)
  let possible (l) := ∃ a ∈ T i, D.lists.Accurate z l a
  have fold (l : List (Tree X)) (p : D.lists.allowed l) (k : ∀ t ∈ l, possible t.kids) :
      possible l := by
    induction l with
    | nil =>
      exact ⟨_,grows _ _ _ _ (Nat.zero_le i) (Finset.mem_singleton_self _),D.at_empty z _ h.empty⟩
    | cons t r ih =>
      obtain ⟨u,l⟩ := t
      obtain ⟨hu,q⟩ := List.forall_mem_cons.mp p
      change everywhere D.allowed (.node u l) at hu
      rw [everywhere_node] at hu
      obtain ⟨b,hb,eb⟩ := ih q (List.forall_mem_cons.mp k).2
      obtain ⟨a,ha,ea⟩ := (List.forall_mem_cons.mp k).1
      obtain ⟨v,hv,ev⟩ := e.complete _ hu.1
      exact ⟨_,cl (more i _ _ _ hv ha hb),
        D.split_cons.accurate push h.cons (D.split_node.accurate top h.node ev ea) eb⟩
  intro l hl
  have subtree (t) (a : D.trees.allowed t) : possible t.kids := by
    induction t using Tree.pieces_induction with
    | _ x u _ ih =>
      change everywhere D.allowed (.node x u) at a
      rw [everywhere_node] at a
      exact fold u a.2 (fun t ht => ih t ht (a.2 t ht))
  obtain ⟨a,ha,m⟩ := fold l hl (fun t ht => subtree _ (hl t ht))
  exact ⟨_,grows _ _ _ _ hi ha,m⟩

end Kind
end Recognizer
end Cyclic
end Covering
