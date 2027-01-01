module

public import Covering.GridClasses

@[expose] public section
open Set Topology
namespace Covering
namespace Grid
open Free Classes Representatives Dictionary

variable {X Y Z : Type}

theorem relabel (F : Frame X Y) (t : Tree Y) (x) (m : F.above x t) :
    ∃ u : Tree X, vertices u = vertices t ∧
      (Frame.mk F.rel F.refl F.trans Eq).above x u ∧ Weak (fun y a => F.allows a y) t u := by
  revert x
  let G : Frame X X := ⟨F.rel,F.refl,F.trans,Eq⟩
  apply Tree.pieces_induction (P := fun v => ∀ x, F.above x v →
    ∃ u : Tree X, vertices u=vertices v ∧ G.above x u ∧ Weak (fun y a => F.allows a y) v u) t
  intro a l _ ih x hx
  rw [Frame.above] at hx
  obtain ⟨y,h,e,k⟩ := hx
  choose g hg using fun i : {i // i ∈ l} => ih _ i.property y (k _ i.property)
  refine ⟨.node y (l.attach.map g),?_,?_,?_⟩
  · simp only [vertices_node,List.map_map]
    rw [List.map_congr_left (l := l.attach) (f := vertices ∘ g)
      (g := vertices ∘ Subtype.val) (fun i _ => (hg i).1)]
    simp [Function.comp_def]
  · rw [Frame.above]
    refine ⟨y,h,rfl,?_⟩
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact (hg i).2.1
  exact .hit e fun v hv =>
    .skip (List.mem_map.mpr ⟨⟨v,hv⟩,List.mem_attach _ _,rfl⟩) (hg ⟨v,hv⟩).2.2

theorem weak_map (f : X → Y) (t : Tree X) :
    Weak (fun x y => f x=y) t (Codes.liftTree f t) := by
  apply Tree.pieces_induction (P := fun u => Weak (fun x y => f x=y) u (Codes.liftTree f u)) t
  intro a l _ ih
  rw [Codes.liftTree]
  exact .hit rfl fun u hu => .skip (List.mem_map.mpr ⟨u,hu,rfl⟩) (ih u hu)

variable {S : Sorts} {A M : Type} [Finite A] [Monoid M] [Finite M]

namespace Truth
variable (U : Truth A S) (T : Tests (Word A))

def marked (z : Space T) : Set (Col S) := {a | ∃ y, point T y=z ∧ U.holds y a}

theorem marked_closed (a) : IsClosed {z | a ∈ U.marked T z} := by
  have e : {z | a ∈ U.marked T z} = point T '' {y | U.holds y a} := by
    ext z
    exact ⟨fun ⟨y,h,k⟩ => ⟨y,k,h⟩,fun ⟨y,h,k⟩ => ⟨y,k,h⟩⟩
  rw [e]
  exact ((U.fiber a).isCompact.image (cont T)).isClosed

def systemFrame : Frame (Space T) (Set (Col S)) :=
  ⟨(· ≤ ·),le_refl,le_trans,fun x a => a.Nonempty ∧ a ⊆ U.marked T x⟩

omit [Finite A] in
theorem class_test (t : Test S) (x) :
    satisfies T.compare U.holds x t ↔ (U.systemFrame T).above (point T x) t := by
  revert x
  apply Tree.pieces_induction (P := fun u => ∀ x, satisfies T.compare U.holds x u ↔
    (U.systemFrame T).above (point T x) u) t
  intro a l _ ih x
  rw [satisfies,Frame.above]
  constructor
  · rintro ⟨ne,y,h,e,k⟩
    refine ⟨point T y,(order T _ _).mpr h,⟨ne,?_⟩,fun v hv => (ih v hv y).mp (k _ hv)⟩
    intro i hi
    obtain ⟨z,hz,m⟩ := e i hi
    exact ⟨z,((Classes.eq T _ _).mpr hz).symm,m⟩
  rintro ⟨c,h,⟨ne,e⟩,k⟩
  obtain ⟨y,rfl⟩ := onto T c
  refine ⟨ne,y,(order T _ _).mp h,?_,fun v hv => (ih v hv y).mpr (k _ hv)⟩
  intro i hi
  obtain ⟨z,hz,m⟩ := e hi
  exact ⟨z,(Classes.eq T _ _).mp hz.symm,m⟩

omit [Finite A] in
theorem fill (ne : ∀ y, ∃ a, U.holds y a)
    (u : Tree (Space T)) (x) (h : (original _).above x u) :
    (U.systemFrame T).above x (Codes.liftTree (U.marked T) u) := by
  revert x
  apply Tree.pieces_induction (P := fun u => ∀ x, (original _).above x u →
    (U.systemFrame T).above x (Codes.liftTree (U.marked T) u)) u
  intro a l _ ih x h
  rw [Frame.above] at h
  obtain ⟨y,m,e,k⟩ := h
  obtain rfl : y=a := e
  obtain ⟨z,hz⟩ := onto T y
  obtain ⟨i,hi⟩ := ne z
  rw [Codes.liftTree,Frame.above]
  refine ⟨y,m,⟨⟨i,z,hz,hi⟩,Subset.rfl⟩,?_⟩
  intro v hv
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hv
  exact ih t ht y (k t ht)

end Truth

variable (I : Input A M) (b : Basis) (w c : Sizes) (n j : ℕ)
local notation "T" => positive b A j
local notation "U" => eval I b w c n (j+1)

def atVertex (r : Req M n) (a : Space (positive b A j)) :=
  ∃ y, point (positive b A j) y=a ∧ supported I b w c n (j+1) y r

theorem branch_classes (ok : sufficient M w c n) (x) (t) :
    branch I b w c n j x t ↔ ∃ u : Tree (Space (T)), vertices u ≤ w n ∧
      (original _).above (point (T) x) u ∧ Weak (atVertex I b w c n j) t u := by
  unfold branch allowed piAt
  rw [Truth.profile_eq]
  constructor
  · rintro ⟨s,⟨sz,k⟩,m⟩
    obtain ⟨u,e,h,p⟩ := relabel _ _ _ (((U).class_test (T) s x).mp k)
    refine ⟨u,e.trans_le sz,h,Weak.compose (p := atVertex I b w c n j) ?_ m p⟩
    rintro r a d ⟨i,hi,q⟩ g
    obtain ⟨z,hz,l⟩ := g.2 hi
    exact ⟨z,hz,i,l,q⟩
  rintro ⟨u,sz,h,m⟩
  let f := (U).marked (T)
  have k := (U).fill (T) (nonempty_at I b w c n (j+1) ok) u _ h
  refine ⟨Codes.liftTree f u,⟨(Codes.tree_size _ _).trans_le sz,
    ((U).class_test (T) _ x).mpr k⟩,Weak.compose (p := choiceAt (serves w c n)) ?_ m
      (weak_map f u)⟩
  rintro r a _ ⟨z,hz,i,hi,q⟩ rfl
  exact ⟨i,⟨z,hz,hi⟩,q⟩

end Grid
end Covering
