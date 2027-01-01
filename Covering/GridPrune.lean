module

public import Covering.GridLimit

@[expose] public section
open Set
namespace Covering
namespace Grid
open Presentation

variable {X Y Z : Type}

def mass (l : List (Tree X)) := (l.map vertices).sum

theorem part_le {l : List (Tree X)} {t} (h : t ∈ l) : vertices t ≤ mass l := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [mass,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|m
    · exact Nat.le_add_right _ _
    exact (ih m).trans (Nat.le_add_left _ _)

theorem submass (l : List (Tree X)) (f : Tree X → List (Tree Y))
    (h : ∀ u ∈ l, mass (f u) ≤ vertices u) :
    mass (l.map f).flatten ≤ mass l := by
  induction l with
  | nil => simp [mass]
  | cons a l ih =>
    have m := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.map_cons,List.flatten_cons]
    simp only [mass,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a List.mem_cons_self) m

open scoped Classical in
noncomputable def prune (f : X → Set Y) : Tree X → List (Template Y)
  | .node a l =>
    let k := (l.map (prune f)).flatten
    if (f a).Nonempty then [.node (f a) k] else k

variable (f : X → Set Y)

theorem pruned_size (t : Tree X) : mass (prune f t) ≤ vertices t := by
  classical
  apply Tree.pieces_induction (P := fun u => mass (prune f u) ≤ vertices u) t
  intro a l _ ih
  have h := submass l (prune f) ih
  rw [prune,vertices_node]
  by_cases ne : (f a).Nonempty
  · simp only [ne,ite_true,mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,vertices_node]
    exact Nat.add_le_add_left h _
  simp only [ne,ite_false]
  exact h.trans (Nat.le_add_left _ _)

theorem pruned_valid (r : Set Y → X → Prop) (hr : ∀ a, r (f a) a) (t : Tree X) :
    ∀ v ∈ prune f t, everywhere Set.Nonempty v ∧ Weak r v t := by
  classical
  apply Tree.pieces_induction (P := fun u => ∀ v ∈ prune f u,
    everywhere Set.Nonempty v ∧ Weak r v u) t
  intro a l _ ih
  have aux : ∀ v ∈ (l.map (prune f)).flatten,
      everywhere Set.Nonempty v ∧ Weak r v (.node a l) := by
    intro v hv
    obtain ⟨_,h,hv⟩ := List.mem_flatten.mp hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact ⟨(ih u hu v hv).1,.skip hu (ih u hu v hv).2⟩
  rw [prune]
  by_cases ne : (f a).Nonempty
  · simp only [ne,ite_true,List.mem_singleton]
    rintro _ rfl
    rw [everywhere_node]
    exact ⟨⟨ne,fun _ m => (aux _ m).1⟩,.hit (hr _) fun _ m => (aux _ m).2⟩
  simpa only [ne,ite_false] using aux

theorem pruned_map (r : Z → X → Prop) (s : Z → Set Y → Prop) (ok : Z → Prop)
    (keep : ∀ z a, ok z → r z a → (f a).Nonempty ∧ s z (f a))
    {u t} (m : Weak r u t) (k : everywhere ok u) :
    ∃ v ∈ prune f t, Weak s u v := by
  classical
  induction m with
  | @hit z a l b e _ ih =>
    rw [everywhere_node] at k
    obtain ⟨ne,h⟩ := keep z a k.1 e
    simp only [prune,ne,ite_true,List.mem_singleton,exists_eq_left] at ih ⊢
    exact .hit h fun u hu => ih u hu (k.2 _ hu)
  | @skip a l t u hu _ ih =>
    obtain ⟨v,hv,w⟩ := ih k
    have k' : v ∈ (l.map (prune f)).flatten :=
      List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,hv⟩
    rw [prune]
    by_cases ne : (f a).Nonempty
    · simp only [ne,ite_true,List.mem_singleton,exists_eq_left]
      exact .skip k' w
    simp only [ne,ite_false]
    exact ⟨v,k',w⟩

variable {S T : Sorts} {K : ℕ}

def choiceAt (p : Col S → X → Prop) (x : X) (s : Set (Col S)) := ∃ a ∈ s, p a x

def allowed (p : Col S → X → Prop) (E : D S K) (t : Tree X) :=
  ∃ u ∈ E.val, Weak (choiceAt p) t u

theorem allowed_mono {p : Col S → X → Prop} {E F : D S K} {t}
    (h : E ≤ F) (m : allowed p E t) : allowed p F t := by
  obtain ⟨u,hu,w⟩ := m
  exact ⟨u,h hu,w⟩

namespace Link
variable (g : Link S T)

def trim (s : Set (Col T)) := {a | ∃ b ∈ s, g.liftCol a ≤ b}

theorem narrow (p : Col S → X → Prop) (q : Col T → X → Prop) (ok : X → Prop)
    (keep : ∀ x b, ok x → q b x → ∃ a, g.liftCol a ≤ b ∧ p a x)
    {E : D T K} {t} (h : everywhere ok t) (m : allowed q E t) :
    allowed p (g.small K E) t := by
  obtain ⟨u,hu,w⟩ := m
  have step (x s) (k : ok x) (j : choiceAt q x s) :
      (g.trim s).Nonempty ∧ choiceAt p x (g.trim s) := by
    obtain ⟨b,hb,z⟩ := j
    obtain ⟨a,l,d⟩ := keep x b k z
    exact ⟨⟨a,b,hb,l⟩,a,⟨b,hb,l⟩,d⟩
  obtain ⟨v,hv,r⟩ := pruned_map g.trim _ _ _ step w h
  refine ⟨v,(g.small_iff le_rfl E v).mpr ?_,r⟩
  have sz := ((part_le hv).trans (pruned_size g.trim u)).trans (E.property.1 _ hu).1
  obtain ⟨ne,sub⟩ := pruned_valid g.trim (fun s z => s ⊆ g.trim z)
    (fun _ => Subset.rfl) u v hv
  refine ⟨sz,E.property.2 _ hu _ (by rw [g.lift_size]; exact sz) ((g.lift_marks _).mpr ne) ?_⟩
  refine Weak.compose (p := Presentation.weight) ?_ (g.lift_weak v).2 sub
  rintro _ _ _ rfl k _ ⟨a,ha,rfl⟩
  exact k ha

theorem widen (p : Col S → X → Prop) (q : Col T → X → Prop)
    (keep : ∀ a x, p a x → q (g.liftCol a) x) {E : D S K} {t}
    (h : allowed p E t) : allowed q (g.large K E) t := by
  obtain ⟨u,hu,w⟩ := h
  refine ⟨_,g.lift_mem le_rfl E hu,Weak.compose (p := choiceAt q) ?_ w (g.lift_weak u).1⟩
  rintro x _ _ ⟨a,ha,m⟩ rfl
  exact ⟨_,⟨a,ha,rfl⟩,keep a x m⟩

end Link
end Grid
end Covering
