module

public import Covering.Requests

@[expose] public section
open Set
namespace Covering

variable {M X A W C : Type}

def vertices (t : Tree C) : ℕ :=
  match (), t with
  | (), .node _ l => 1 + (l.map vertices).sum

theorem vertices_node (a : C) (l : List (Tree C)) :
    vertices (.node a l) = 1 + (l.map vertices).sum := by conv_lhs => unfold vertices

def everywhere (p : C → Prop) (t : Tree C) : Prop :=
  match (), (), t with
  | (), (), .node a l => p a ∧ ∀ t ∈ l, everywhere p t

theorem everywhere_node (p : C → Prop) (a : C) (l : List (Tree C)) :
    everywhere p (.node a l) = (p a ∧ ∀ t ∈ l, everywhere p t) := by conv_lhs => unfold everywhere

def dominates (A B : Set (Color M)) :=
  A.Nonempty ∧ ∀ a ∈ A, ∃ b ∈ B, Color.below a b

def valid (K : ℕ) (L : Lower M) :=
  (∀ t ∈ L, vertices t ≤ K ∧ everywhere Set.Nonempty t) ∧
  ∀ t ∈ L, ∀ u, Aligned (fun A B _ => dominates A B) u t t → u ∈ L

def restrictedP [TopologicalSpace W] (R : Comparison W) (ok : W → Color M → Prop)
    (K : ℕ) (w : W) : Lower M := {t | vertices t ≤ K ∧ satisfies R ok w t}

def maps (G : Frame X (Color M)) (p : X) : Template (Color M) → Prop
  | .node A l => ∃ s, G.rel p s ∧ (∀ a ∈ A, G.allows s a) ∧ ∀ t ∈ l, maps G s t

theorem joined_size {r : C → C → C → Prop} {t u v : Template C} (h : Joined r t u v) :
    vertices t = vertices u ∧ vertices t = vertices v := by
  induction h with
  | node l _ _ _ ih =>
    simp only [vertices_node,List.map_map]
    constructor
    · rw [List.map_congr_left (l := l) (f := vertices ∘ Prod.fst)
        (g := fun i : Triple C => vertices i.2.1) (fun i hi => (ih i hi).1)]
      rfl
    rw [List.map_congr_left (l := l) (f := vertices ∘ Prod.fst)
      (g := fun i : Triple C => vertices i.2.2) (fun i hi => (ih i hi).2)]
    rfl

def timesLower [Monoid M] (L K : Lower M) := templateProduct Color.product L K

variable [TopologicalSpace W] {R : Comparison W} {ok : W → Color M → Prop}

theorem satisfied_nodes {t : Template (Color M)} {x : W} (h : satisfies R ok x t)
    (p : Color M → Prop) (hp : ∀ y a, R.rel x y → ok y a → p a) :
    everywhere (fun U => U.Nonempty ∧ ∀ a ∈ U, p a) t := by
  revert x
  apply Tree.pieces_induction (P := fun t => ∀ {x}, satisfies R ok x t →
    (∀ y a, R.rel x y → ok y a → p a) → everywhere (fun U => U.Nonempty ∧ ∀ a ∈ U, p a) t) t
  intro A l _ ih x hx k
  rw [satisfies] at hx
  rw [everywhere_node]
  obtain ⟨hn,y,hy,ha,hk⟩ := hx
  refine ⟨⟨hn,?_⟩,fun u hu => ih u hu (hk u hu) fun z a hz => k z a (R.trans hy hz)⟩
  intro a h
  obtain ⟨z,hz,ho⟩ := ha a h
  exact k z a (R.trans hy hz.1) ho

theorem satisfied_weaken (hw : (R.frame ok).Weakening Color.below)
    {t u v : Template (Color M)}
    (h : Aligned (fun A B _ => dominates A B) u t v) {x : W} (hs : satisfies R ok x t) :
    vertices u = vertices t ∧ satisfies R ok x u := by
  induction h generalizing x with
  | node l h _ ih =>
    rw [satisfies] at hs ⊢
    obtain ⟨_,y,hy,ha,hk⟩ := hs
    have k (i) (hi : i ∈ l) := ih i hi (hk _ (List.mem_map.mpr ⟨i,hi,rfl⟩))
    constructor
    · simp only [vertices_node,List.map_map]
      have e : l.map (vertices ∘ Prod.fst) = l.map (fun t => vertices t.2.1) :=
        List.map_congr_left fun i hi => (k i hi).1
      rw [e]
      rfl
    refine ⟨h.1,y,hy,?_,?_⟩
    · intro a ha'
      obtain ⟨b,hb,he⟩ := h.2 a ha'
      obtain ⟨z,hz,ho⟩ := ha b hb
      exact ⟨z,hz,hw ho he⟩
    intro r hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
    exact (k i hi).2

theorem restricted_valid (hw : (R.frame ok).Weakening Color.below) (K : ℕ) (x : W) :
    valid K (restrictedP R ok K x) := by
  constructor
  · intro t ht
    refine ⟨ht.1,?_⟩
    have h := satisfied_nodes ht.2 (fun _ => True) (fun _ _ _ _ => trivial)
    simpa only [implies_true,and_true] using h
  intro t ht u hu
  obtain ⟨e,hs⟩ := satisfied_weaken hw hu ht.2
  exact ⟨e.symm ▸ ht.1,hs⟩

theorem satisfied_maps (G : Frame X (Color M)) (σ : W → X)
    (mono : ∀ x y, R.rel x y → G.rel (σ x) (σ y))
    (same : ∀ x y, R.rel x y → R.rel y x → σ x=σ y)
    (push : ∀ x a, ok x a → G.allows (σ x) a)
    {t : Template (Color M)} {x : W} (h : satisfies R ok x t) :
    maps G (σ x) t := by
  revert x
  apply Tree.pieces_induction (P := fun u => ∀ {x}, satisfies R ok x u → maps G (σ x) u) t
  intro A l _ ih x hx
  rw [satisfies] at hx
  obtain ⟨_,y,hy,ha,hk⟩ := hx
  rw [maps]
  refine ⟨σ y,mono _ _ hy,?_,fun u hu => ih u hu (hk u hu)⟩
  intro a h
  obtain ⟨z,hz,ho⟩ := ha a h
  rw [same y z hz.1 hz.2]
  exact push z a ho

theorem satisfied_closed [CompactSpace W] [T2Space W] (hc : ∀ a, IsClosed {x | ok x a})
    (t : Template (Color M)) : IsClosed {x | satisfies R ok x t} := by
  apply Tree.pieces_induction (P := fun u => IsClosed {x | satisfies R ok x u}) t
  intro A l _ ih
  by_cases hn : A.Nonempty
  · simp only [satisfies,hn,true_and]
    apply closed_some
    apply IsClosed.inter (R.closed_rel continuous_fst continuous_snd)
    apply IsClosed.inter
    · apply closed_all
      intro a
      apply closed_all
      intro _
      apply closed_some
      exact (R.closed_same continuous_fst.snd continuous_snd).inter ((hc a).preimage continuous_snd)
    exact closed_all fun t => closed_all fun ht => (ih t ht).preimage continuous_snd
  simp [satisfies,hn]

theorem restricted_product [Monoid W] [Monoid M] [CompactSpace W] [ContinuousMul W]
    (law : ProductLaws R) (col : ColorLaws ok Color.product) (K : ℕ) (x y : W) :
    restrictedP R ok K (x*y) = timesLower (restrictedP R ok K x) (restrictedP R ok K y) := by
  ext t
  constructor
  · rintro ⟨hs,ht⟩
    obtain ⟨u,v,h,hu,hv⟩ := template_split law col t ht
    obtain ⟨a,b⟩ := joined_size h
    exact ⟨u,⟨a ▸ hs,hu⟩,v,⟨b ▸ hs,hv⟩,h⟩
  rintro ⟨u,⟨hs,hu⟩,v,⟨_,hv⟩,h⟩
  exact ⟨(joined_size h).1.symm ▸ hs,template_mul law col h hu hv⟩

end Covering
