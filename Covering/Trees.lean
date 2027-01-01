module

public import Mathlib.Order.WellFoundedSet
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sets

@[expose] public section
open Set
namespace Covering

inductive Tree (C : Type) where
  | node (label : C) (children : List (Tree C))

structure Frame (W C : Type) where
  rel : W → W → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  allows : W → C → Prop

def preorderFrame (W C : Type) [Preorder W] (allows : W → C → Prop) : Frame W C :=
  ⟨(· ≤ ·),le_refl,le_trans,allows⟩

variable {W V C : Type}

namespace Frame
variable (F : Frame W C)

def above (x : W) : Tree C → Prop
  | .node a l => ∃ y, F.rel x y ∧ F.allows y a ∧ ∀ (t : Tree C) (_ht : t ∈ l), above y t
termination_by t => sizeOf t
decreasing_by
  exact Nat.lt_of_lt_of_eq
    (Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem _ht) (Nat.le_add_left _ _))
    (Tree.node.sizeOf_spec a l).symm

def accepts (t : Tree C) : Prop := ∃ x, F.above x t

theorem down {x y : W} (h : F.rel x y) {t : Tree C} (ht : F.above y t) : F.above x t := by
  cases t
  rw [above] at ht ⊢
  obtain ⟨z,hz,ha,hk⟩ := ht
  exact ⟨z,F.trans h hz,ha,hk⟩

theorem map_above (G : Frame V C) (σ : W → V)
    (hr : ∀ {x y}, F.rel x y → G.rel (σ x) (σ y))
    (ha : ∀ {x a}, F.allows x a → G.allows (σ x) a)
    (x : W) (t : Tree C) (h : F.above x t) : G.above (σ x) t := by
  cases he : t with
  | node a l =>
    rw [he,above] at h
    rw [above]
    obtain ⟨y,hy,hc,hk⟩ := h
    exact ⟨σ y,hr hy,ha hc,fun u hu => map_above G σ hr ha y u (hk u hu)⟩
termination_by sizeOf t
decreasing_by
  subst t
  have := List.sizeOf_lt_of_mem hu
  simp only [Tree.node.sizeOf_spec]
  omega

end Frame

namespace Tree

def root : Tree C → C | node a _ => a
def kids : Tree C → List (Tree C) | node _ l => l

/-- Semantic containment in every labelled preorder. -/
def weaker (s t : Tree C) : Prop :=
  ∀ (V : Type) (G : Frame V C) (x : V), G.above x t → G.above x s

instance : IsPreorder (Tree C) weaker where
  refl _ := fun _ _ _ h => h
  trans _ _ _ h k := fun V G x a => h V G x (k V G x a)

theorem below_parent {s t : Tree C} (h : s ∈ t.kids) : weaker s t := by
  intro V G x hx
  cases t with
  | node a l =>
    rw [Frame.above] at hx
    obtain ⟨y,hy,_,hk⟩ := hx
    exact G.down hy (hk s h)

theorem kids_smaller {s t : Tree C} (h : s ∈ t.kids) : sizeOf s < sizeOf t :=
  @Tree.casesOn C (fun x => s ∈ x.kids → sizeOf s < sizeOf x) t
    (fun a l hl =>
      Nat.lt_of_lt_of_eq
        (Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem hl) (Nat.le_add_left _ _))
        (Tree.node.sizeOf_spec a l).symm)
    h

theorem thin {l k : List (Tree C)} (h : List.SublistForall₂ weaker l k)
    (G : Frame V C) (y : V) (hk : ∀ t ∈ k, G.above y t) : ∀ t ∈ l, G.above y t := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    simp only [List.forall_mem_cons] at hk ⊢
    exact ⟨h V G y hk.1,ih hk.2⟩
  | cons_right _ ih => exact ih fun t ht => hk t (List.mem_cons_of_mem _ ht)

theorem join_weaker {s t : Tree C} (he : s.root = t.root)
    (hl : List.SublistForall₂ weaker s.kids t.kids) : weaker s t := by
  cases s with
  | node a l =>
    cases t with
    | node b k =>
      change a = b at he
      subst b
      intro V G x hx
      rw [Frame.above] at hx ⊢
      obtain ⟨y,h,ha,hk⟩ := hx
      exact ⟨y,h,ha,thin hl G y hk⟩

open Set.PartiallyWellOrderedOn

theorem children_pwo (f : ℕ → Tree C) (bad : IsBadSeq weaker univ f)
    (minimal : ∀ n, IsMinBadSeq weaker sizeOf univ n f) :
    {s | ∃ n, s ∈ (f n).kids}.PartiallyWellOrderedOn weaker := by
  classical
  rw [iff_forall_not_isBadSeq]
  intro g hg
  choose p hp using (show ∀ i, ∃ n, g i ∈ (f n).kids from hg.1)
  have exists_value : ∃ m, ∃ j, p j = m := ⟨p 0,0,rfl⟩
  obtain ⟨n,hn'⟩ := Nat.find_spec exists_value
  have hn (i : ℕ) : p n ≤ p i := hn' ▸ Nat.find_min' exists_value ⟨i,rfl⟩
  let k := p n
  let z (i : ℕ) := if i < k then f i else g (n+(i-k))
  apply minimal k z (fun i hi => (ite_eq_left hi).symm)
  · simpa [z,k] using kids_smaller (hp n)
  refine ⟨fun _ => mem_univ _,?_⟩
  intro i j hij h
  unfold z at h
  split at h <;> rename_i hi
  · split at h <;> rename_i hj
    · exact bad.2 i j hij h
    let a := n+(j-k)
    have lt : i < p a := lt_of_lt_of_le hi (hn a)
    exact bad.2 i (p a) lt fun X G x hx => h X G x (below_parent (hp a) X G x hx)
  split at h
  · omega
  exact hg.2 (n+(i-k)) (n+(j-k)) (by omega) h

theorem tree_wqo [Finite C] : WellQuasiOrdered (@weaker C) := by
  rw [← partiallyWellOrderedOn_univ_iff,iff_not_exists_isMinBadSeq sizeOf]
  rintro ⟨f,bad,hm⟩
  have h := (children_pwo f bad hm).partiallyWellOrderedOn_sublistForall₂ weaker
  have q : WellQuasiOrdered (@Eq C) := Finite.wellQuasiOrdered _
  obtain ⟨g,hg⟩ := q.exists_monotone_subseq (fun i => (f i).root)
  obtain ⟨i,j,hij,hl⟩ := h.exists_lt (f := fun i => (f (g i)).kids)
    fun i _ hx => ⟨g i,hx⟩
  exact bad.2 _ _ (g.strictMono hij) (join_weaker (hg _ _ hij.le) hl)

theorem finite_basis [Finite C] (S : Set (Tree C)) :
    ∃ B : Set (Tree C), B.Finite ∧ B ⊆ S ∧ ∀ t ∈ S, ∃ s ∈ B, weaker s t := by
  classical
  by_contra! hn
  let I := {B : Set (Tree C) // B.Finite ∧ B ⊆ S}
  choose next hnext hbad using fun i : I => hn i.val i.property.1 i.property.2
  let seq : ℕ → I := Nat.rec ⟨∅,finite_empty,empty_subset _⟩ fun _ i =>
    ⟨insert (next i) i.val,i.property.1.insert _,insert_subset (hnext i) i.property.2⟩
  have mem {i j : ℕ} (h : i < j) : next (seq i) ∈ (seq j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      change next (seq i) ∈ insert (next (seq j)) (seq j).val
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|k
      · exact mem_insert _ _
      exact mem_insert_of_mem _ (ih k)
  obtain ⟨i,j,hij,h⟩ := tree_wqo (fun n => next (seq n))
  exact hbad (seq j) _ (mem hij) h

def pieces : Tree C → Set (Tree C)
  | node a l => insert (.node a l) (Set.iUnion fun t => Set.iUnion fun (_ht : t ∈ (l : List (Tree C))) => pieces t)
termination_by t => sizeOf t
decreasing_by exact kids_smaller (t := node a l) _ht

theorem pieces_finite (t : Tree C) : t.pieces.Finite := by
  cases t with
  | node a l =>
    rw [pieces]
    apply Set.Finite.insert
    exact l.finite_toSet.biUnion fun s hs => pieces_finite s
termination_by sizeOf t
decreasing_by exact kids_smaller (t := node a l) hs

theorem pieces_induction {P : Tree C → Prop} (t : Tree C)
    (h : ∀ a l, node a l ∈ t.pieces → (∀ s ∈ l, P s) → P (node a l)) : P t := by
  cases he : t with
  | node a l =>
    rw [he] at h
    apply h a l (by rw [pieces]; exact mem_insert _ _)
    intro u hu
    exact pieces_induction u fun b k hm => h b k (by
      rw [pieces]
      exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨u,hu,hm⟩))
termination_by sizeOf t
decreasing_by subst t; exact kids_smaller (t := node a l) hu

end Tree

namespace Frame

def Exact (F : Frame W C) (G : Frame V C) : Prop :=
  ∀ t, F.accepts t ↔ G.accepts t

def Weakening (F : Frame W C) (weaken : C → C → Prop) : Prop :=
  ∀ {x a b}, F.allows x a → weaken b a → F.allows x b

theorem exact_frame [Finite C] (F : Frame W C) (inh : ∀ w, ∃ a, F.allows w a)
    (weaken : C → C → Prop) (hw : F.Weakening weaken) :
    ∃ (X : Type) (_ : Finite X) (G : Frame X C) (σ : W → X),
      F.Exact G ∧ (∀ x, ∃ a, G.allows x a) ∧ G.Weakening weaken ∧
      (∀ x y, F.rel x y → G.rel (σ x) (σ y)) ∧
      (∀ x y, F.rel x y → F.rel y x → σ x = σ y) ∧
      (∀ x a, F.allows x a → G.allows (σ x) a) ∧
      (∀ x y, G.rel x y → G.rel y x → x = y) := by
  classical
  obtain ⟨B,fin,bad,basis⟩ := Tree.finite_basis {t | ¬F.accepts t}
  let U := ⋃ t ∈ B, t.pieces
  have hU : U.Finite := fin.biUnion fun t _ => t.pieces_finite
  let : Finite U := hU.to_subtype
  let f (x : W) : Set U := {t | F.above x t.val}
  let X := range f
  let σ (x : W) : X := ⟨f x,x,rfl⟩
  let G : Frame X C := {
    rel := fun x y => y.val ⊆ x.val
    refl := fun _ => Subset.rfl
    trans := fun a b => b.trans a
    allows := fun s a => ∃ x, σ x = s ∧ F.allows x a }
  have mono : ∀ {x y}, F.rel x y → G.rel (σ x) (σ y) :=
    fun h _ ht => F.down h ht
  have push : ∀ {x a}, F.allows x a → G.allows (σ x) a := fun h => ⟨_,rfl,h⟩
  have anti (x y) (h : G.rel x y) (k : G.rel y x) : x = y :=
    Subtype.ext (Subset.antisymm k h)
  refine ⟨X,inferInstance,G,σ,?_,?_,?_,fun _ _ => mono,
    fun _ _ h k => anti _ _ (mono h) (mono k),fun _ _ => push,anti⟩
  · intro t
    constructor
    · rintro ⟨x,h⟩
      exact ⟨σ x,F.map_above G σ mono push x t h⟩
    intro ht
    by_contra hf
    obtain ⟨u,hu,he⟩ := basis t hf
    have pull : ∀ x, G.above x u → ∀ w, σ w = x → F.above w u := by
      apply Tree.pieces_induction (P := fun r => ∀ x, G.above x r →
        ∀ w, σ w = x → F.above w r) u
      intro a l hnode ih x hx w ew
      rw [above] at hx
      obtain ⟨s,hs,⟨v,rfl,hv⟩,hk⟩ := hx
      have hreal : F.above v (.node a l) := by
        rw [above]
        exact ⟨v,F.refl _,hv,fun r hr => ih r hr (σ v) (hk r hr) v rfl⟩
      have mem : Tree.node a l ∈ U := mem_iUnion₂.mpr ⟨u,hu,hnode⟩
      subst x
      exact hs (a := ⟨_,mem⟩) hreal
    obtain ⟨x,hx⟩ := ht
    obtain ⟨w,hw'⟩ := x.property
    exact bad hu ⟨w,pull x (he X G x hx) w (Subtype.ext hw')⟩
  · intro s
    obtain ⟨x,hx⟩ := s.property
    obtain ⟨a,ha⟩ := inh x
    exact ⟨a,x,Subtype.ext hx,ha⟩
  · rintro x a b ⟨w,rfl,ha⟩ hb
    exact ⟨w,rfl,hw ha hb⟩

end Frame
end Covering
