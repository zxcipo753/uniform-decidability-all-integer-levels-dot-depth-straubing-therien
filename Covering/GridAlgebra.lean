module

public import Covering.AllWindows
public import Covering.Slices
public import Covering.ComparisonLevels

@[expose] public section
open Set
namespace Covering
namespace Grid
open Presentation

/-- All grade vectors at one depth, with their common ordered slice. -/
structure Sorts where
  V : Type
  B : Type
  grades : Finite V
  fin : Finite B
  mon : Monoid B
  ord : PartialOrder B
  mono : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d

attribute [instance] Sorts.grades Sorts.fin Sorts.mon Sorts.ord
abbrev Col (S : Sorts) := Slice S.V S.B
abbrev Test (S : Sorts) := Template (Col S)
abbrev D (S : Sorts) (K : ℕ) := {E : Set (Test S) // Presentation.bounded K E}

variable {S : Sorts} {K : ℕ}

instance : Finite (D S K) := by
  apply Set.Finite.to_subtype
  refine (finite_trees (B := Set (Col S)) K).powerset.subset ?_
  exact fun _ h _ ht => (h.1 _ ht).1

def times (a b c : Col S) := a.tag=b.tag ∧ a.tag=c.tag ∧ a.data ≤ b.data*c.data

/-- A frame with a designated set of starts and a downward closed
set of available colors at each state. Starts may be empty. -/
structure Scene (S : Sorts) where
  X : Type
  F : Frame X (Col S)
  start : Set X
  lower : ∀ {x a b}, F.allows x b → a ≤ b → F.allows x a

namespace Scene
variable (P Q R : Scene S)

def marks : Frame P.X (Set (Col S)) :=
  ⟨P.F.rel,P.F.refl,P.F.trans,fun x s => s.Nonempty ∧ ∀ a ∈ s, P.F.allows x a⟩

theorem inhabited_nodes {x t} (h : P.marks.above x t) : everywhere Set.Nonempty t := by
  revert x
  apply Tree.pieces_induction (P := fun u => ∀ {x}, P.marks.above x u →
    everywhere Set.Nonempty u) t
  intro a l _ ih x k
  rw [Frame.above] at k
  obtain ⟨y,_,h,hk⟩ := k
  rw [everywhere_node]
  exact ⟨h.1,fun u hu => ih u hu (hk u hu)⟩

theorem weaken {t u : Test S} (h : Weak Presentation.weight t u) (ne : everywhere Set.Nonempty t)
    {x} (ok : P.marks.above x u) : P.marks.above x t := by
  induction h generalizing x with
  | hit k _ ih =>
    rw [Frame.above] at ok ⊢
    rw [everywhere_node] at ne
    obtain ⟨y,e,m,g⟩ := ok
    refine ⟨y,e,⟨ne.1,?_⟩,fun a ha => ih a ha (ne.2 a ha)
      (by rw [Frame.above]; exact ⟨y,P.marks.refl _,m,g⟩)⟩
    intro a ha
    obtain ⟨b,hb,l⟩ := k a ha
    exact P.lower (m.2 b hb) l
  | skip m _ ih =>
    rw [Frame.above] at ok
    obtain ⟨_,e,_,g⟩ := ok
    exact P.marks.down e (ih ne (g _ m))

def read (K : ℕ) : D S K := by
  refine ⟨{t | vertices t ≤ K ∧ ∃ x ∈ P.start, P.marks.above x t},?_,?_⟩
  · rintro t ⟨sz,x,_,h⟩
    exact ⟨sz,P.inhabited_nodes h⟩
  rintro t ⟨_,x,hx,h⟩ u sz ne w
  exact ⟨sz,x,hx,P.weaken w ne h⟩

theorem sim (K : ℕ) (f : P.X → Q.X) (starts : ∀ x ∈ P.start, f x ∈ Q.start)
    (ord : ∀ {x y}, P.F.rel x y → Q.F.rel (f x) (f y))
    (inc : ∀ {x a}, P.F.allows x a → Q.F.allows (f x) a) :
    P.read K ≤ Q.read K := by
  rintro _ ⟨sz,x,hx,h⟩
  exact ⟨sz,f x,starts _ hx,P.marks.map_above Q.marks f ord
    (fun m => ⟨m.1,fun i hi => inc (m.2 i hi)⟩) _ _ h⟩

def pair : Scene S where
  X := P.X × Q.X
  F := {
    rel := fun x y => P.F.rel x.1 y.1 ∧ Q.F.rel x.2 y.2
    refl := fun x => ⟨P.F.refl _,Q.F.refl _⟩
    trans := fun h k => ⟨P.F.trans h.1 k.1,Q.F.trans h.2 k.2⟩
    allows := fun x a => ∃ b c : S.B, P.F.allows x.1 ⟨a.tag,b⟩ ∧
      Q.F.allows x.2 ⟨a.tag,c⟩ ∧ a.data ≤ b*c
  }
  start := P.start ×ˢ Q.start
  lower := by
    rintro _ a b ⟨u,v,h,k,l⟩ ⟨e,m⟩
    exact ⟨u,v,by rw [e]; exact h,by rw [e]; exact k,m.trans l⟩

theorem split (t : Test S) {x} (h : (P.pair Q).marks.above x t) :
    ∃ u v, Joined times t u v ∧ P.marks.above x.1 u ∧ Q.marks.above x.2 v := by
  revert x
  apply Tree.pieces_induction (P := fun t => ∀ {x}, (P.pair Q).marks.above x t →
    ∃ u v, Joined times t u v ∧ P.marks.above x.1 u ∧ Q.marks.above x.2 v) t
  intro a l _ ih x ht
  rw [Frame.above] at ht
  obtain ⟨y,hy,⟨hn,ha⟩,kids⟩ := ht
  let b := {i | P.F.allows y.1 i}
  let c := {i | Q.F.allows y.2 i}
  have cov : ∀ i ∈ a, ∃ j ∈ b, ∃ k ∈ c, times i j k := by
    intro i hi
    obtain ⟨j,k,hj,hk,m⟩ := ha i hi
    exact ⟨_,hj,_,hk,rfl,rfl,m⟩
  obtain ⟨i,hi⟩ := hn
  obtain ⟨j,hj,k,hk,_⟩ := cov i hi
  choose u v info using fun s : {s // s ∈ l} => ih _ s.property (kids _ s.property)
  let triples : List (Triple (Col S)) := l.attach.map fun s => (s.val,u s,v s)
  have key : triples.map Prod.fst = l := by simp [triples,Function.comp_def]
  have allKids (r : Triple (Col S)) (hr : r ∈ triples) :
      Joined times r.1 r.2.1 r.2.2 ∧ P.marks.above y.1 r.2.1 ∧ Q.marks.above y.2 r.2.2 := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact info s
  have join := Joined.node triples ⟨i,hi⟩ cov fun r hr => (allKids r hr).1
  rw [key] at join
  refine ⟨_,_,join,?_,?_⟩
  · rw [Frame.above]
    refine ⟨y.1,hy.1,⟨⟨j,hj⟩,fun _ m => m⟩,?_⟩
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact (allKids r hr).2.1
  rw [Frame.above]
  refine ⟨y.2,hy.2,⟨⟨k,hk⟩,fun _ m => m⟩,?_⟩
  intro t ht
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
  exact (allKids r hr).2.2

theorem join {t u v : Test S} (m : Joined times t u v) {x y}
    (h : P.marks.above x u) (k : Q.marks.above y v) :
    (P.pair Q).marks.above (x,y) t := by
  induction m generalizing x y with
  | node l ne cov _ ih =>
    rw [Frame.above] at h
    rw [Frame.above] at k
    erw [Frame.above]
    obtain ⟨i,hi,mi,ki⟩ := h
    obtain ⟨j,hj,mj,kj⟩ := k
    refine ⟨(i,j),⟨hi,hj⟩,⟨ne,?_⟩,?_⟩
    · intro a ha
      obtain ⟨b,hb,c,hc,e,f,g⟩ := cov a ha
      exact ⟨b.data,c.data,by rw [e]; exact mi.2 b hb,by rw [f]; exact mj.2 c hc,g⟩
    intro t ht
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ht
    exact ih r hr (ki _ (List.mem_map.mpr ⟨r,hr,rfl⟩)) (kj _ (List.mem_map.mpr ⟨r,hr,rfl⟩))

theorem pair_eq (K : ℕ) :
    ((P.pair Q).read K).val = templateProduct times (P.read K).val (Q.read K).val := by
  ext t
  constructor
  · rintro ⟨sz,x,hx,h⟩
    obtain ⟨u,v,m,hu,hv⟩ := P.split Q t h
    obtain ⟨e,f⟩ := joined_size m
    exact ⟨u,⟨e ▸ sz,_,hx.1,hu⟩,v,⟨f ▸ sz,_,hx.2,hv⟩,m⟩
  rintro ⟨_,⟨sz,x,hx,h⟩,_,⟨_,y,hy,k⟩,m⟩
  exact ⟨(joined_size m).1.trans_le sz,(x,y),⟨hx,hy⟩,P.join Q m h k⟩

end Scene
end Grid
end Covering
