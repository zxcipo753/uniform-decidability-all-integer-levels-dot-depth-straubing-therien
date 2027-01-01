module

public import Covering.Compact
public import Covering.Trees

@[expose] public section
open Set
namespace Covering
variable {W X C : Type} [TopologicalSpace W]

def Comparison.frame (R : Comparison W) (ok : W → C → Prop) : Frame W C :=
  ⟨R.rel,R.refl,R.trans,ok⟩

/-- One class per node, a possibly different true word for each demand. -/
def satisfies (R : Comparison W) (ok : W → C → Prop) (x : W) : Tree (Set C) → Prop
  | .node A l => A.Nonempty ∧ ∃ y, R.rel x y ∧
      (∀ a ∈ A, ∃ z, R.Same y z ∧ ok z a) ∧ ∀ t ∈ l, satisfies R ok y t

def decorated (G : Frame X C) : Tree X → Tree (Set C)
  | .node p l => .node {a | G.allows p a} (l.map (decorated G))

def increasing (G : Frame X C) (s : X) : Tree X → Prop
  | .node p l => G.rel s p ∧ ∀ t ∈ l, increasing G p t

namespace Frame

variable (G : Frame X C) (F : Frame W C)

/-- All finite demands starting above the state can be met above this word. -/
def rich (s : X) (x : W) := ∀ t, G.above s t → F.above x t

omit [TopologicalSpace W] in
theorem rich_down {s p : X} {x : W} (h : G.rich F s x) (e : G.rel s p) : G.rich F p x :=
  fun _ ht => h _ (G.down e ht)

variable [CompactSpace W] [T2Space W]
variable (hc : IsClosed {p : W × W | F.rel p.1 p.2}) (ha : ∀ a, IsClosed {x | F.allows x a})

include hc ha

theorem above_closed (t : Tree C) : IsClosed {x | F.above x t} := by
  apply Tree.pieces_induction (P := fun u => IsClosed {x | F.above x u}) t
  intro a l _ ih
  simp only [above]
  apply closed_some
  exact hc.inter (((ha a).inter (closed_all fun u => closed_all fun hu =>
    ih u hu)).preimage continuous_snd)

theorem rich_closed (s : X) : IsClosed {x | G.rich F s x} :=
  closed_all fun t => closed_all fun _ => F.above_closed hc ha t

theorem rich_branch {s : X} {a : C} {K : Set W} (hk : IsClosed K)
    (h : ∀ l : List (Tree C), (∀ t ∈ l, G.above s t) →
      ∃ y ∈ K, F.allows y a ∧ ∀ t ∈ l, F.above y t) :
    ∃ y ∈ K, F.allows y a ∧ G.rich F s y := by
  classical
  let I := {t : Tree C // G.above s t}
  obtain ⟨y,⟨hy,hy'⟩,h'⟩ := compact_choice (hk.inter (ha a))
    (fun t : I => F.above_closed hc ha t.val) fun f => by
      let l := f.toList.map Subtype.val
      have gl : ∀ t ∈ l, G.above s t := by
        intro t ht
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp ht
        exact u.property
      obtain ⟨w,hw,hw',hw''⟩ := h l gl
      exact ⟨w,⟨hw,hw'⟩,fun i hi => hw'' i.val
        (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr hi,rfl⟩)⟩
  exact ⟨y,hy,hy',fun t ht => h' ⟨t,ht⟩⟩

theorem initial_rich (exactness : F.Exact G) {s : X} {a : C} (h : G.allows s a) :
    ∃ y, F.allows y a ∧ G.rich F s y := by
  obtain ⟨y,_,hy⟩ := G.rich_branch F hc ha (s := s) (a := a) isClosed_univ fun l gl => by
    have acc : G.accepts (.node a l) := ⟨s,by rw [above]; exact ⟨s,G.refl _,h,gl⟩⟩
    obtain ⟨x,hx⟩ := (exactness _).mpr acc
    rw [above] at hx
    obtain ⟨y,_,hy⟩ := hx
    exact ⟨y,mem_univ _,hy⟩
  exact ⟨y,hy⟩

theorem extend_rich {s : X} {x : W} (hx : G.rich F s x) {a : C} (h : G.allows s a) :
    ∃ y, F.rel x y ∧ F.allows y a ∧ G.rich F s y := by
  apply G.rich_branch F hc ha (K := {y | F.rel x y})
    (hc.preimage (continuous_const.prodMk continuous_id))
  intro l gl
  have k := hx (.node a l) (by rw [above]; exact ⟨s,G.refl _,h,gl⟩)
  rwa [above] at k

end Frame

open scoped Classical
noncomputable def successors [Fintype X] (G : Frame X C) (s : X) : Finset X :=
  Finset.univ.filter fun p => G.rel s p ∧ ¬ G.rel p s

noncomputable def unroll [Fintype X] (G : Frame X C) : ℕ → X → Tree X
  | 0, s => .node s []
  | n+1, s => .node s ((successors G s).toList.map (unroll G n))

theorem unroll_inc [Fintype X] (G : Frame X C) (n : ℕ) {s p : X} (h : G.rel s p) :
    increasing G s (unroll G n p) := by
  induction n generalizing s p with
  | zero => simp [unroll,increasing,h]
  | succ n ih =>
    rw [unroll,increasing]
    refine ⟨h,?_⟩
    intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    exact ih (Finset.mem_filter.mp (Finset.mem_toList.mp hv)).2.1

theorem jump_card [Fintype X] (G : Frame X C) {s p : X} (h : G.rel s p)
    (hn : ¬ G.rel p s) : (successors G p).card < (successors G s).card := by
  apply Finset.card_lt_card
  constructor
  · intro q hq
    obtain ⟨hu,hpq,hqp⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hu,G.trans h hpq,fun e => hqp (G.trans e h)⟩
  intro k
  have z : p ∈ successors G s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hn⟩
  exact (Finset.mem_filter.mp (k z)).2.2 (G.refl _)

variable [CompactSpace W] [T2Space W] (R : Comparison W) (ok : W → C → Prop)
variable (G : Frame X C) (ha : ∀ a, IsClosed {x | ok x a}) (inh : ∀ p, ∃ b, G.allows p b)
include ha inh

theorem realize_decorated {x : W} {s : X} (hx : G.rich (R.frame ok) s x)
    (t : Tree X) (ht : increasing G s t) : satisfies R ok x (decorated G t) := by
  revert x s
  apply Tree.pieces_induction (P := fun u => ∀ {x : W} {s : X}, G.rich (R.frame ok) s x →
    increasing G s u → satisfies R ok x (decorated G u)) t
  intro p l _ ih x s hx ht
  rw [increasing] at ht
  have hr := G.rich_down _ hx ht.1
  obtain ⟨y,hy,hxy,maxi⟩ := R.maximal_above
    (G.rich_closed (R.frame ok) R.closed ha p) hr
  rw [decorated,satisfies]
  refine ⟨inh p,y,hxy,?_,?_⟩
  · intro a hp
    obtain ⟨z,hz,ho,hr'⟩ := G.extend_rich (R.frame ok) R.closed ha hy hp
    exact ⟨z,⟨hz,maxi z hr' hz⟩,ho⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  exact ih v hv hy (ht.2 v hv)

theorem unfold_exact (ex : (R.frame ok).Exact G) {s : X} {a : C}
    (h : G.allows s a) (t : Tree X) (ht : increasing G s t) :
    ∃ u, ok u a ∧ satisfies R ok u (decorated G t) := by
  obtain ⟨x,hx,hr⟩ := G.initial_rich (R.frame ok) R.closed ha ex h
  exact ⟨x,hx,realize_decorated R ok G ha inh hr t ht⟩

theorem unfold_state [Fintype X] (ex : (R.frame ok).Exact G) {s : X} {a : C}
    (h : G.allows s a) :
    ∃ u, ok u a ∧ satisfies R ok u (decorated G (unroll G (Fintype.card X) s)) :=
  unfold_exact R ok G ha inh ex h _ (unroll_inc G _ (G.refl s))

end Covering
