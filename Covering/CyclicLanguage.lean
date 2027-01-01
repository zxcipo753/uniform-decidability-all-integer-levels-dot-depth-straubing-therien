module

public import Covering.CyclicReachable

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

/-- A finite top-down transition can place the node at any permitted
position q below p. All children start from q, independently. -/
structure Grammar (A P : Type) where
  places : A → P → P → Bool

namespace Grammar
variable {X A P : Type} [Fintype P] [DecidableEq P] (G : Grammar A P)

def head (a : A) (U : Finset P) :=
  Finset.univ.filter fun p => ∃ q ∈ U, G.places a p q = true

def start (alphabet : X → A) : Tree X → Finset P
  | .node x l => G.head (alphabet x) ((l.map (start alphabet)).foldr (· ∩ ·) Finset.univ)

def kids (alphabet : X → A) (l : List (Tree X)) :=
  (l.map (G.start alphabet)).foldr (· ∩ ·) Finset.univ

theorem start_iff (f : X → A) (t : Tree X) (p : P) :
    p ∈ G.start f t ↔
    ∃ q, G.places (f t.root) p q = true ∧ ∀ u ∈ t.kids, q ∈ G.start f u := by
  have mem (q : P) (l : List (Tree X)) :
      q ∈ G.kids f l ↔ ∀ u ∈ l, q ∈ G.start f u := by
    induction l with
    | nil => simp [kids]
    | cons a l ih =>
      rw [List.forall_mem_cons,← ih]
      exact Finset.mem_inter
  cases t with
  | node a l =>
    rw [start]
    change p ∈ G.head (f a) (G.kids f l) ↔ _
    simp only [head,Finset.mem_filter,Finset.mem_univ,true_and,mem,Tree.root,Tree.kids]
    exact exists_congr fun _ => and_comm

def allStarts (letters : Finset A) :=
  reachable letters G.head Finset.univ (fun a b => a ∩ b)

variable (letters : Finset A) (alphabet : X → A) (permitted : X → Prop)
  (complete : ∀ a, a ∈ letters ↔ ∃ x, permitted x ∧ alphabet x=a)
include complete in
theorem states_exact (U : Finset P) :
    U ∈ G.allStarts letters ↔ ∃ t, everywhere permitted t ∧ G.start alphabet t=U :=
  exact_states _ _ _ _ _ _ _ (G.kids alphabet) ⟨complete,fun _ _ => by rw [start]; rfl,rfl,fun _ _ => rfl⟩ U

def includes (p q : Finset P) := decide (∀ U ∈ G.allStarts letters,
  (∃ i ∈ p, i ∈ U) → ∃ j ∈ q, j ∈ U)

def accepts (p : Finset P) (t : Tree X) := ∃ i ∈ p, i ∈ G.start alphabet t

include complete in
theorem inclusion_iff (p q : Finset P) :
    G.includes letters p q = true ↔
      ∀ t, everywhere permitted t → G.accepts alphabet p t → G.accepts alphabet q t := by
  rw [includes,decide_eq_true_eq]
  constructor
  · exact fun h t ht => h _ ((G.states_exact letters alphabet permitted complete _).mpr ⟨t,ht,rfl⟩)
  intro h U m
  obtain ⟨t,ht,rfl⟩ := (G.states_exact letters alphabet permitted complete U).mp m
  exact h t ht

variable (Y : Type) (pos : P → Tree Y)
  (rel : X → Y → Prop)

theorem weak_at {Y : Type} (rel : X → Y → Prop) (t : Tree X) (v : Tree Y) :
    Weak rel t v ↔ ∃ u ∈ v.pieces, rel t.root u.root ∧ ∀ a ∈ t.kids, Weak rel a u := by
  constructor
  · intro h
    induction h with
    | hit e k => exact ⟨_,Presentation.piece_self _,e,k⟩
    | skip m _ ih =>
      obtain ⟨u,hu,r⟩ := ih
      exact ⟨u,by rw [Tree.pieces]; exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨_,m,hu⟩),r⟩
  rintro ⟨⟨a,l⟩,hu,h,k⟩
  cases t
  exact Presentation.piece_skip hu (.hit h k)

variable {Y}
theorem recognizes (step : ∀ x p q, G.places (alphabet x) p q=true ↔
    pos q ∈ (pos p).pieces ∧ rel x (pos q).root)
    (full : ∀ p, ∀ u ∈ (pos p).pieces, ∃ q, pos q = u) (t : Tree X) (p : P) :
    p ∈ G.start alphabet t ↔ Weak rel t (pos p) := by
  induction t using Tree.pieces_induction generalizing p with
  | _ x l _ ih =>
    rw [start_iff,weak_at]
    simp only [Tree.root,Tree.kids,step]
    constructor
    · rintro ⟨q,⟨m,h⟩,k⟩
      exact ⟨_,m,h,fun u hu => (ih _ hu q).mp (k u hu)⟩
    rintro ⟨u,m,h,k⟩
    obtain ⟨q,rfl⟩ := full p u m
    exact ⟨_,⟨m,h⟩,fun v hv => (ih _ hv q).mpr (k v hv)⟩

end Grammar
end Recognizer
end Cyclic
end Covering
