module

public import Covering.CyclicMachine

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

open Codes
variable {B X D : Type}

def family (p : B → D) (r : X → D → Prop) (x : X) (m : Finset B) :=
  ∃ b ∈ m, r x (p b)

theorem member_spec (x : Tree B) (b : B) (l : List (Tree B)) :
    x ∈ (Tree.node b l).pieces ↔ x = Tree.node b l ∨ ∃ t ∈ l, x ∈ t.pieces := by
  simp [Tree.pieces]

def partD [DecidableEq B] (x : Tree B) : ∀ t : Tree B, Decidable (x ∈ t.pieces)
  | .node b l => by
    rw [member_spec]
    letI : DecidablePred (fun t : {t // t ∈ l} => x ∈ t.val.pieces) :=
      fun t => partD x t.val
    exact decidable_of_iff (x = Tree.node b l ∨ ∃ t ∈ l.attach, x ∈ t.val.pieces) (by simp)
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem t.property
  simp only [Tree.node.sizeOf_spec]
  omega

theorem part_le {x t : Tree B} (m : x ∈ t.pieces) : vertices x ≤ vertices t := by
  induction t using Tree.pieces_induction with
  | _ b l _ ih =>
    rcases (member_spec _ _ _).mp m with rfl|⟨u,hu,h⟩
    · exact le_rfl
    have e := List.single_le_sum (fun n _ => Nat.zero_le n) _
      (List.mem_map.mpr ⟨u,hu,rfl⟩ : vertices u ∈ l.map vertices)
    rw [vertices_node]
    exact (ih _ hu h).trans (e.trans (Nat.le_add_left _ _))

variable [DecidableEq B] [Fintype B] (K : ℕ)

abbrev Position (B : Type) [DecidableEq B] [Fintype B] (K : ℕ) :=
  ↥(trees (Finset B) K)

def templateGrammar (B : Type) [DecidableEq B] [Fintype B] (K : ℕ) :
    Grammar (Finset B) (Position B K) where
  places s t u := by
    letI := partD u.val t.val
    exact decide (u.val ∈ t.val.pieces ∧ ∃ b ∈ u.val.root, b ∈ s)

theorem template_start (f : X → Finset B) (x : Tree X) (p : Position B K) :
    p ∈ (templateGrammar B K).start f x ↔ Weak (fun a s => ∃ b ∈ s, b ∈ f a) x p.val := by
  apply Grammar.recognizes _ _ Subtype.val
  · intros; simp only [templateGrammar,decide_eq_true_eq]
  intro t u h
  exact ⟨⟨u,(tree_mem _ _).mpr ((part_le h).trans ((tree_mem _ _).mp t.property))⟩,rfl⟩

theorem weak_map {X Y V : Type} (f : Y → V) (p : X → V → Prop) (x : Tree X) (u : Tree Y) :
    Weak p x (liftTree f u) ↔ Weak (fun a b => p a (f b)) x u := by
  have up : Weak (fun y z => f y=z) u (liftTree f u) := by
    induction u using Tree.pieces_induction with
    | _ a l _ ih =>
      rw [liftTree]
      exact .hit rfl fun t ht => .skip (List.mem_map.mpr ⟨_,ht,rfl⟩) (ih _ ht)
  have down : Weak (fun z y => f y=z) (liftTree f u) u := by
    clear up
    induction u using Tree.pieces_induction with
    | _ a l _ ih =>
      rw [liftTree]
      refine .hit rfl ?_
      intro t ht
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
      exact .skip hv (ih _ hv)
  exact ⟨fun h => Weak.compose (fun m e => e.symm ▸ m) h down,
    fun h => Weak.compose (fun m e => e ▸ m) h up⟩

variable {M : Type} [Monoid M] [Finite M] {w c : Sizes} {n : ℕ}

def templateSet (g : B → Cyclic.C M w c n) (s : Finset (Position B K)) :=
  Codes.sets (fun t : Position B K => Codes.liftTree (Codes.sets g) t.val) s

theorem language_spec (g : B → Cyclic.C M w c n) (f : Req M n → Finset B)
    (labels : ∀ x b, b ∈ f x ↔ serves w c n (g b) x) (s : Finset (Position B K))
    (E : Grid.D (sorts M w c n) (w n)) (repr : E.val=templateSet K g s) (t : Br M n) :
    (templateGrammar B K).accepts f s t ↔ t ∈ lang w c n E := by
  change _ ↔ ∃ u ∈ E.val, Weak (choiceAt (serves w c n)) t u
  rw [repr,templateSet,Codes.ex_mem]
  unfold Grammar.accepts
  refine exists_congr fun i => and_congr_right fun _ => ?_
  rw [template_start,weak_map]
  have e : (fun a s => ∃ b ∈ s, b ∈ f a) =
      (fun a m => choiceAt (serves w c n) a (Codes.sets g m)) := by
    funext a m
    simp only [choiceAt,Codes.ex_mem,labels]
  rw [e]

end Recognizer
end Cyclic
end Covering
