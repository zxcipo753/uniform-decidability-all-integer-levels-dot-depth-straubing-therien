module

public import Covering.CyclicPair

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

namespace Grammar
variable {X P Q : Type} [Fintype X] (mul : X → X → X → Prop)
  [chk : ∀ x y z, Decidable (mul x y z)]
  [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]
  (G : Grammar X P) (H : Grammar X Q)

def times : Grammar X (P × Q) where
  places x u v := decide (∃ a b, mul x a b ∧ G.places a u.1 v.1 = true ∧ H.places b u.2 v.2 = true)

theorem times_iff (t : Tree X) (p : Finset P) (q : Finset Q) :
    (times mul G H).accepts id (p ×ˢ q) t ↔
      ∃ u v, Aligned mul t u v ∧ G.accepts id p u ∧ H.accepts id q v :=
  pairs_iff G H _ id id id mul (fun _ _ _ _ _ => decide_eq_true_iff) t p q

variable [DecidableEq X]
def inclusion (p : Finset P) (q : Finset Q) :=
  G.check H (Finset.univ.image fun x => (x,x)) p q

theorem inclusion_spec (p : Finset P) (q : Finset Q) :
    G.inclusion H p q = true ↔ ∀ t, G.accepts id p t → H.accepts id q t := by
  have vac (t : Tree X) : everywhere (fun _ => True) t := by
    induction t using Tree.pieces_induction with
    | _ a l _ ih => rw [everywhere_node]; exact ⟨trivial,ih⟩
  rw [inclusion,check_spec G H id id _ _ _ (fun _ => True) (by simp)]
  exact ⟨fun h t => h t (vac t),fun h t _ => h t⟩

end Grammar

namespace Base
variable {M P : Type} [Fintype M] [DecidableEq M] [Monoid M] [Fintype P] [DecidableEq P]
  (G : Grammar M P)

def mul (x y z : M) := x=y*z

instance (x y z : M) : Decidable (mul x y z) := by unfold mul; infer_instance

def product (p q r : Finset P) :=
  G.inclusion (Grammar.times mul G G) p (q ×ˢ r)

def middle (p q z : Finset P) :=
  G.inclusion (Grammar.times mul (Grammar.times mul G G) G) p ((q ×ˢ z) ×ˢ q)

theorem product_spec (p q r : Finset P) :
    product G p q r = true ↔ ∀ t, G.accepts id p t →
      ∃ u v, mult (M := M) 0 t u v ∧ G.accepts id q u ∧ G.accepts id r v := by
  rw [product,Grammar.inclusion_spec]
  simp only [Grammar.times_iff]
  rfl

theorem middle_spec (p q z : Finset P) :
    middle G p q z = true ↔ ∀ t, G.accepts id p t →
      ∃ a ∈ {u | G.accepts id q u}, ∃ d ∈ {u | G.accepts id z u},
        ∃ e ∈ {u | G.accepts id q u}, ∃ v, mult (M := M) 0 t v e ∧ mult (M := M) 0 v a d := by
  rw [middle,Grammar.inclusion_spec]
  simp only [Grammar.times_iff]
  constructor
  · intro h t m
    obtain ⟨v,e,l,⟨a,d,k,f,g⟩,y⟩ := h t m
    exact ⟨a,f,d,g,e,y,v,l,k⟩
  intro h t m
  obtain ⟨a,f,d,g,e,y,v,l,k⟩ := h t m
  exact ⟨v,e,l,⟨a,d,k,f,g⟩,y⟩

end Base
end Recognizer
end Cyclic
end Covering
