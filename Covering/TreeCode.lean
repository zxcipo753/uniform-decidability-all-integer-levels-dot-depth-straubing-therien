module

public import Covering.Codes

@[expose] public section
open Set
namespace Covering
namespace Codes
variable {B C : Type}

def liftTree (f : B → C) : Tree B → Tree C
  | .node a l => .node (f a) (l.map (liftTree f))

theorem undo {f : B → C} {g : C → B} (h : Function.LeftInverse g f) :
    Function.LeftInverse (liftTree g) (liftTree f) := by
  intro t
  apply Tree.pieces_induction (P := fun u => liftTree g (liftTree f u) = u) t
  intro a l _ ih
  simp only [liftTree,h a,List.map_map,Tree.node.injEq,true_and]
  exact (List.map_congr_left (g := id) (fun u hu => ih u hu)).trans (List.map_id _)

theorem tree_bij {f : B → C} (h : Function.Bijective f) :
    Function.Bijective (liftTree f) := by
  let e := Equiv.ofBijective f h
  exact ⟨(undo e.left_inv).injective,(undo e.right_inv).surjective⟩

theorem tree_size (f : B → C) (t : Tree B) : vertices (liftTree f t) = vertices t := by
  apply Tree.pieces_induction (P := fun u => vertices (liftTree f u) = vertices u) t
  intro a l _ ih
  simp only [liftTree,vertices_node,List.map_map]
  rw [List.map_congr_left (l := l) (f := vertices ∘ liftTree f) (g := vertices) ih]

theorem node_iff {p : C → C → C → Prop} {a b c l u v} :
    Aligned p (.node a l) (.node b u) (.node c v) ↔
    p a b c ∧ alignedList (Aligned p) l u v := by
  constructor
  · intro h
    generalize ea : Tree.node a l = x at h
    generalize eb : Tree.node b u = y at h
    generalize ec : Tree.node c v = z at h
    cases h with
    | node k h hk =>
      obtain ⟨rfl,rfl⟩ := Tree.node.inj ea
      obtain ⟨rfl,rfl⟩ := Tree.node.inj eb
      obtain ⟨rfl,rfl⟩ := Tree.node.inj ec
      exact ⟨h,k,rfl,rfl,rfl,hk⟩
  exact fun h => aligned_node h.1 h.2

theorem list_iff {p : C → C → C → Prop} {a b c l u v} :
    alignedList p (a::l) (b::u) (c::v) ↔ p a b c ∧ alignedList p l u v := by
  constructor
  · rintro ⟨_|⟨⟨x,y,z⟩,t⟩,ha,hb,hc,h⟩
    · contradiction
    simp only [List.map_cons,List.cons.injEq,List.forall_mem_cons] at *
    obtain ⟨rfl,rfl⟩ := ha
    obtain ⟨rfl,rfl⟩ := hb
    obtain ⟨rfl,rfl⟩ := hc
    exact ⟨h.1,t,rfl,rfl,rfl,h.2⟩
  rintro ⟨h,t,rfl,rfl,rfl,k⟩
  exact ⟨(a,b,c)::t,rfl,rfl,rfl,List.forall_mem_cons.mpr ⟨h,k⟩⟩

theorem same_length {p : C → C → C → Prop} {l u v} (h : alignedList p l u v) :
    l.length = u.length ∧ l.length = v.length := by
  obtain ⟨_,rfl,rfl,rfl,_⟩ := h
  simp

variable (f : B → C) (p : C → C → C → Prop)
    (test : ∀ a b c, Decidable (p (f a) (f b) (f c)))

mutual
def alignD : ∀ a b c, Decidable (Aligned p (liftTree f a) (liftTree f b) (liftTree f c))
  | .node a l, .node b u, .node c v => by
    rw [liftTree,liftTree,liftTree]
    letI := test a b c
    letI := listD l u v
    exact decidable_of_iff _ node_iff.symm

def listD : ∀ l u v : List (Tree B), Decidable (alignedList (Aligned p)
    (l.map (liftTree f)) (u.map (liftTree f)) (v.map (liftTree f)))
  | [], [], [] => isTrue ⟨[],rfl,rfl,rfl,by simp⟩
  | a::l, b::u, c::v => by
    letI := alignD a b c
    letI := listD l u v
    exact decidable_of_iff _ list_iff.symm
  | [], _::_, _ => isFalse fun h => by have := (same_length h).1; simp at this
  | [], [], _::_ => isFalse fun h => by have := (same_length h).2; simp at this
  | _::_, [], _ => isFalse fun h => by have := (same_length h).1; simp at this
  | _::_, _::_, [] => isFalse fun h => by have := (same_length h).2; simp at this
end

mutual
def treeEq [DecidableEq B] : DecidableEq (Tree B)
  | .node a l, .node b u => by
    letI := kidsEq l u
    exact decidable_of_iff (a=b ∧ l=u) (by rw [Tree.node.injEq])
def kidsEq [DecidableEq B] : DecidableEq (List (Tree B))
  | [], [] => isTrue rfl
  | a::l, b::u => by
    letI := treeEq a b
    letI := kidsEq l u
    exact decidable_of_iff (a=b ∧ l=u) (by rw [List.cons.injEq])
  | [], _::_ => isFalse (by intro h; contradiction)
  | _::_, [] => isFalse (by intro h; contradiction)
end

instance [DecidableEq B] : DecidableEq (Tree B) := treeEq

end Codes
end Covering
