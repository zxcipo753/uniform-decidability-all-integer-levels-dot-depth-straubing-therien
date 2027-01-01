module

public import Covering.CyclicTemplates

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

structure Device (X : Type) where
  B : Type
  enum : Fintype B
  eq : DecidableEq B
  read : X → Finset B
  letters : Finset (Finset B)
  full : ∀ a, a ∈ letters ↔ ∃ x, read x=a

attribute [instance] Device.eq Device.enum

namespace Device
variable {X : Type} (D : Device X) (K : ℕ)

abbrev Pos := Position D.B K
abbrev machine := templateGrammar D.B K

def language (p : Finset (D.Pos K)) : Set (Tree X) :=
  {t | (D.machine K).accepts D.read p t}

def incl (p q : Finset (D.Pos K)) := (D.machine K).includes D.letters p q

theorem trivial_all (t : Tree X) : everywhere (fun _ => True) t := by
  induction t using Tree.pieces_induction with
  | _ _ _ _ ih => rw [everywhere_node]; exact ⟨trivial,ih⟩

theorem alphabet_ok (a) : a ∈ D.letters ↔ ∃ x, True ∧ D.read x = a := by
  simp only [D.full,true_and]

theorem incl_spec (p q : Finset (D.Pos K)) :
    D.incl K p q = true ↔ D.language K p ⊆ D.language K q := by
  rw [incl,Grammar.inclusion_iff _ _ _ _ D.alphabet_ok]
  exact ⟨fun h t => h t (trivial_all _),fun h _ _ m => h m⟩

abbrev Mask := Finset (D.Pos K)
def children (l : List (Tree X)) := (l.map ((D.machine K).start D.read)).toFinset

def runRoot (a : Finset D.B) (u : Finset (D.Mask K)) :=
  (D.machine K).head a (Finset.univ.filter fun p => ∀ v ∈ u, p ∈ v)

theorem node (x : X) (l : List (Tree X)) :
    (D.machine K).start D.read (.node x l) = D.runRoot K (D.read x) (D.children K l) := by
  ext p
  rw [Grammar.start_iff]
  simp only [Tree.root,Tree.kids,runRoot,Grammar.head,Finset.mem_filter,Finset.mem_univ,true_and,children,List.mem_toFinset,List.forall_mem_map]
  exact exists_congr fun q => and_comm

def forests :=
  sweep D.letters (D.runRoot K) (fun a b => insert a b) {∅}

theorem forest_ok (u) : u ∈ D.forests K ↔ ∃ l, D.children K l = u := by
  unfold forests
  rw [sweep_eq]
  have law : Laws D.letters (D.runRoot K) ∅ (fun a b => insert a b)
      D.read (fun _ => True) ((D.machine K).start D.read) (D.children K) :=
    ⟨D.alphabet_ok,D.node K,rfl,fun _ _ => by simp [children]⟩
  constructor
  · intro h
    obtain ⟨l,_,e⟩ := sound _ _ _ _ _ _ _ _ law _ h
    exact ⟨l,e⟩
  rintro ⟨l,rfl⟩
  exact total _ _ _ _ _ _ _ _ law l (fun t _ => trivial_all t)

variable {M : Type} {n : ℕ} (B : Device (Req M n))
abbrev Entry := B.B × Fin (K+1) × Finset (B.Pos K)

def rootSet (a : Finset B.B) (j : ℕ) (u : Finset (B.Mask K)) : Finset (Entry K B) :=
  Finset.univ.filter fun b => b.1 ∈ a ∧ b.2.1.val=j ∧
    (∀ y ∈ u, ∃ i ∈ b.2.2, i ∈ y)

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 650000
def ascend : Device (Req M (n+1)) where
  B := Entry K B
  enum := inferInstance
  eq := inferInstance
  read x := rootSet K B (B.read x.2.root) x.1 (B.children K x.2.kids)
  letters := B.letters.biUnion fun a => (B.forests K).biUnion fun u =>
    (Finset.range (K+2)).image fun j => rootSet K B a j u
  full := by
    intro z
    constructor
    · intro m
      obtain ⟨a,h,e⟩ := Finset.mem_biUnion.mp m
      obtain ⟨u,t,g⟩ := Finset.mem_biUnion.mp e
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp g
      obtain ⟨x,rfl⟩ := (B.full _).mp h
      obtain ⟨l,rfl⟩ := (B.forest_ok K _).mp t
      exact ⟨linked j x l,rfl⟩
    rintro ⟨x,rfl⟩
    rw [Finset.mem_biUnion]
    refine ⟨B.read x.2.root,(B.full _).mpr ⟨x.2.root,rfl⟩,?_⟩
    rw [Finset.mem_biUnion]
    refine ⟨B.children K x.2.kids,(B.forest_ok K _).mpr ⟨x.2.kids,rfl⟩,?_⟩
    rw [Finset.mem_image]
    refine ⟨min x.1 (K+1),Finset.mem_range.mpr (by omega),?_⟩
    ext i
    simp only [rootSet,Finset.mem_filter,Finset.mem_univ,true_and]
    have := i.2.1.isLt
    exact and_congr_right fun _ => and_congr_left fun _ => by omega

theorem read_step (e : Entry K B) (x : Req M (n+1)) :
    e ∈ (ascend K B).read x ↔ e.1 ∈ B.read x.2.root ∧ e.2.1.val=x.1 ∧
      ∀ t ∈ x.2.kids, t ∈ B.language K e.2.2 := by
  let x2 : Br M n := x.2
  change e ∈ rootSet K B (B.read x2.root) x.1 (B.children K x2.kids) ↔
    e.1 ∈ B.read x2.root ∧ e.2.1.val = x.1 ∧ ∀ t ∈ x2.kids, t ∈ B.language K e.2.2
  simp only [rootSet,Finset.mem_filter,Finset.mem_univ,true_and,children,List.mem_toFinset,List.forall_mem_map]
  rfl

variable (M : Type) [Fintype M] [DecidableEq M]
def levels (K : ℕ) : (i : ℕ) → Device (Req M i)
  | 0 => {
    B := M
    enum := inferInstance
    eq := inferInstance
    read x := {x}
    letters := Finset.univ.image fun x : M => ({x} : Finset M)
    full := by
      intro a
      simp only [Finset.mem_image,Finset.mem_univ,true_and]
      rfl }
  | i+1 => ascend K (levels K i)

end Device
end Recognizer
end Cyclic
end Covering
