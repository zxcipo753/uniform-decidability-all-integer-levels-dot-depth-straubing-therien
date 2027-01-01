module

public import Covering.CyclicLanguage

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

namespace Grammar
variable {X A B C P Q : Type} [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (G : Grammar A P) (H : Grammar B Q) (J : Grammar C (P × Q))
  (f : X → A) (g : X → B) (h : X → C) (mul : X → X → X → Prop)
  (step : ∀ x p q i j, J.places (h x) (p,q) (i,j) = true ↔
    ∃ a b, mul x a b ∧ G.places (f a) p i = true ∧ H.places (g b) q j = true)

include step
theorem paired (t : Tree X) (p : P) (q : Q) :
    (p,q) ∈ J.start h t ↔ ∃ u v, Aligned mul t u v ∧ p ∈ G.start f u ∧ q ∈ H.start g v := by
  induction t using Tree.pieces_induction generalizing p q with
  | _ x l _ ih =>
    rw [start_iff]
    constructor
    · rintro ⟨⟨i,j⟩,e,k⟩
      obtain ⟨a,b,m,s,r⟩ := (step x p q i j).mp e
      obtain ⟨u,v,w,d,z⟩ := split_list (p := Aligned mul) (l := l)
        (f := fun t => i ∈ G.start f t) (g := fun t => j ∈ H.start g t)
        (fun t m => (ih _ m i j).mp (k _ m))
      exact ⟨_,_,aligned_node m w,(G.start_iff f _ _).mpr ⟨i,s,d⟩,(H.start_iff g _ _).mpr ⟨j,r,z⟩⟩
    rintro ⟨⟨a,u⟩,⟨b,v⟩,m,s,r⟩
    obtain ⟨i,e,d⟩ := (G.start_iff f _ _).mp s
    obtain ⟨j,k,z⟩ := (H.start_iff g _ _).mp r
    rw [Codes.node_iff] at m
    obtain ⟨o,t,rfl,rfl,rfl,y⟩ := m
    refine ⟨(i,j),(step _ _ _ _ _).mpr ⟨a,b,o,e,k⟩,?_⟩
    intro w hw
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hw
    exact (ih _ hw _ _).mpr ⟨_,_,y c hc,d _ (List.mem_map.mpr ⟨_,hc,rfl⟩),
      z _ (List.mem_map.mpr ⟨_,hc,rfl⟩)⟩

theorem pairs_iff (t : Tree X) (p : Finset P) (q : Finset Q) :
    J.accepts h (p ×ˢ q) t ↔ ∃ u v, Aligned mul t u v ∧ G.accepts f p u ∧ H.accepts g q v := by
  constructor
  · rintro ⟨⟨i,j⟩,m,k⟩
    obtain ⟨u,v,e,s,r⟩ := (paired _ _ _ _ _ _ _ step t i j).mp k
    obtain ⟨a,b⟩ := Finset.mem_product.mp m
    exact ⟨u,v,e,⟨i,a,s⟩,j,b,r⟩
  rintro ⟨u,v,e,⟨i,a,s⟩,j,b,r⟩
  exact ⟨(i,j),Finset.mem_product.mpr ⟨a,b⟩,
    (paired _ _ _ _ _ _ _ step t i j).mpr ⟨u,v,e,s,r⟩⟩

omit step
def union (G : Grammar A P) (H : Grammar B Q) : Grammar (A × B) (P ⊕ Q) where
  places a p q := match p,q with
    | .inl i,.inl j => G.places a.1 i j
    | .inr i,.inr j => H.places a.2 i j
    | _,_ => false

theorem union_left (t : Tree X) (i : P) :
    Sum.inl i ∈ (union G H).start (fun x => (f x,g x)) t ↔ i ∈ G.start f t := by
  induction t using Tree.pieces_induction generalizing i with
  | _ a l _ ih =>
    rw [start_iff,start_iff]
    constructor
    · rintro ⟨j|j,m,k⟩
      · exact ⟨j,m,fun t h => (ih t h j).mp (k t h)⟩
      contradiction
    rintro ⟨j,m,k⟩
    exact ⟨.inl j,m,fun t h => (ih t h j).mpr (k t h)⟩

theorem union_right (t : Tree X) (i : Q) :
    Sum.inr i ∈ (union G H).start (fun x => (f x,g x)) t ↔ i ∈ H.start g t := by
  induction t using Tree.pieces_induction generalizing i with
  | _ a l _ ih =>
    rw [start_iff,start_iff]
    constructor
    · rintro ⟨j|j,m,k⟩
      · contradiction
      exact ⟨j,m,fun t h => (ih t h j).mp (k t h)⟩
    rintro ⟨j,m,k⟩
    exact ⟨.inr j,m,fun t h => (ih t h j).mpr (k t h)⟩

def check (letters : Finset (A × B)) (p : Finset P) (q : Finset Q) :=
  (union G H).includes letters (p.image Sum.inl) (q.image Sum.inr)

theorem check_spec (letters : Finset (A × B)) (p : Finset P) (q : Finset Q)
    (permitted : X → Prop) (exactInput : ∀ a, a ∈ letters ↔ ∃ x, permitted x ∧ (f x,g x)=a) :
    G.check H letters p q = true ↔
      ∀ t, everywhere permitted t → G.accepts f p t → H.accepts g q t := by
  rw [check,inclusion_iff _ _ _ _ exactInput]
  simp only [accepts,Finset.exists_mem_image,union_left,union_right]

end Grammar
end Recognizer
end Cyclic
end Covering
