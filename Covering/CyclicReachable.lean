module

public import Covering.CyclicPosition
public import Covering.GridProgram

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

variable {X A S F : Type} [DecidableEq F] (letters : Finset A)
  (root : A → F → S) (nil : F) (cons : S → F → F)

def step (T : Finset F) := T ∪ letters.biUnion fun a =>
  T.biUnion fun l => T.image fun r => cons (root a l) r

def stage : ℕ → Finset F
  | 0 => {nil}
  | i+1 => step letters root cons (stage i)

theorem grows {i j} (h : i ≤ j) :
    stage letters root nil cons i ⊆ stage letters root nil cons j := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans Finset.subset_union_left

/-- The cardinality bound is used only in the termination proof. -/
def sweep [Finite F] (s : Finset F) : Finset F :=
  if _h : step letters root cons s ⊆ s then s else
    sweep (step letters root cons s)
termination_by Nat.card F - s.card
decreasing_by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  have h := Finset.card_lt_card (show s ⊂ step letters root cons s from
    ⟨Finset.subset_union_left,_h⟩)
  have := Finset.card_le_univ (step letters root cons s)
  omega

theorem steady (i : ℕ)
    (h : stage letters root nil cons (i+1) ⊆ stage letters root nil cons i)
    (j : ℕ) (ij : i ≤ j) : stage letters root nil cons j = stage letters root nil cons i := by
  induction ij with
  | refl => rfl
  | step _ ih =>
    rw [stage,ih]
    exact Finset.Subset.antisymm h Finset.subset_union_left

variable (alphabet : X → A) (permitted : X → Prop) (tree : Tree X → S)
  (forest : List (Tree X) → F)

structure Laws : Prop where
  chars : ∀ a, a ∈ letters ↔ ∃ x, permitted x ∧ alphabet x = a
  node : ∀ x l, tree (.node x l) = root (alphabet x) (forest l)
  empty : forest [] = nil
  more : ∀ t l, forest (t::l) = cons (tree t) (forest l)

variable (law : Laws letters root nil cons alphabet permitted tree forest)
include law

theorem sound (j : ℕ) {f : F} (m : f ∈ stage letters root nil cons j) :
    ∃ l, (∀ t ∈ l, everywhere permitted t) ∧ forest l = f := by
  induction j generalizing f with
  | zero => exact ⟨[],by simp,law.empty.trans (Finset.mem_singleton.mp m).symm⟩
  | succ j ih =>
    rw [stage,step] at m
    rcases Finset.mem_union.mp m with h|h
    · exact ih h
    obtain ⟨a,ha,k⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u,hu,e⟩ := Finset.mem_biUnion.mp k
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp e
    obtain ⟨x,hx,rfl⟩ := (law.chars _).mp ha
    obtain ⟨l,hl,rfl⟩ := ih hu
    obtain ⟨r,hr,rfl⟩ := ih hv
    exact ⟨.node x l::r,List.forall_mem_cons.mpr ⟨by rw [everywhere_node]; exact ⟨hx,hl⟩,hr⟩,
      by rw [law.more,law.node]⟩

variable [Fintype F]

omit law in
theorem stable : ∃ i ≤ Fintype.card F,
    stage letters root nil cons (i+1) ⊆ stage letters root nil cons i := by
  by_contra h
  have big (i : ℕ) (hi : i ≤ Fintype.card F+1) :
      i ≤ (stage letters root nil cons i).card := by
    induction i with
    | zero => omega
    | succ i ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt
        (Finset.card_lt_card ⟨grows _ _ _ _ (Nat.le_succ i),fun p => h ⟨i,by omega,p⟩⟩))
  exact Nat.not_succ_le_self _ ((big _ le_rfl).trans (Finset.card_le_univ _))

omit law in
theorem sweep_eq : sweep letters root cons {nil} =
    stage letters root nil cons (Fintype.card F) := by
  obtain ⟨i,hi,u⟩ := stable letters root nil cons
  have go (d j : ℕ) (m : j+d=i) : sweep letters root cons (stage letters root nil cons j) =
      stage letters root nil cons (Fintype.card F) := by
    induction d generalizing j with
    | zero =>
      have e : j=i := by omega
      subst j
      rw [sweep]
      split
      · exact (steady _ _ _ _ i u _ hi).symm
      exact False.elim (by rename_i h; exact h u)
    | succ d ih =>
      rw [sweep]
      split
      · rename_i h
        exact (steady _ _ _ _ j h _ (by omega)).symm
      exact ih (j+1) (by omega)
  exact go i 0 (by omega)

theorem total (l : List (Tree X)) (h : ∀ t ∈ l, everywhere permitted t) :
    forest l ∈ stage letters root nil cons (Fintype.card F) := by
  obtain ⟨i,hi,e⟩ := stable letters root nil cons
  apply grows _ _ _ _ hi
  have base : forest [] ∈ stage letters root nil cons i :=
    grows _ _ _ _ (Nat.zero_le i) (by rw [stage,law.empty]; simp)
  have fold (u : List (Tree X)) (p : ∀ t ∈ u, everywhere permitted t)
      (ind : ∀ t ∈ u, forest t.kids ∈ stage letters root nil cons i) :
      forest u ∈ stage letters root nil cons i := by
    induction u with
    | nil => exact base
    | cons t r ih =>
      rw [List.forall_mem_cons] at p ind
      have b := ih p.2 ind.2
      obtain ⟨a,k⟩ := t
      rw [everywhere_node] at p
      rw [law.more,law.node]
      exact e (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
        ⟨_,(law.chars _).mpr ⟨_,p.1.1,rfl⟩,Finset.mem_biUnion.mpr
          ⟨_,ind.1,Finset.mem_image.mpr ⟨_,b,rfl⟩⟩⟩)))
  apply fold l h
  intro t ht
  have v := h t ht
  clear h ht
  induction t using Tree.pieces_induction with
  | _ a k _ ih =>
    rw [everywhere_node] at v
    exact fold k v.2 (fun u hu => ih _ hu (v.2 _ hu))

variable [DecidableEq S]
def reachable : Finset S :=
  letters.biUnion fun a => (sweep letters root cons {nil}).image (root a)

theorem exact_states (s : S) : s ∈ reachable letters root nil cons ↔
    ∃ t, everywhere permitted t ∧ tree t=s := by
  unfold reachable
  rw [sweep_eq]
  constructor
  · intro m
    obtain ⟨a,ha,h⟩ := Finset.mem_biUnion.mp m
    obtain ⟨x,hx,rfl⟩ := (law.chars _).mp ha
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,hl,rfl⟩ := sound _ _ _ _ _ _ _ _ law _ hf
    exact ⟨.node x l,by rw [everywhere_node]; exact ⟨hx,hl⟩,law.node _ _⟩
  rintro ⟨⟨x,l⟩,e,rfl⟩
  rw [everywhere_node] at e
  exact Finset.mem_biUnion.mpr ⟨_,(law.chars _).mpr ⟨_,e.1,rfl⟩,
    Finset.mem_image.mpr ⟨_,total _ _ _ _ _ _ _ _ law l e.2,(law.node _ _).symm⟩⟩

end Recognizer
end Cyclic
end Covering
