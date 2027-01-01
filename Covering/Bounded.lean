module

public import Covering.TreeCode

@[expose] public section
open Set
namespace Covering
namespace Codes
variable {B C M : Type}

def forests [DecidableEq B] (s : Finset B) : ℕ → Finset (List B)
  | 0 => {[]}
  | n+1 => insert [] (s.biUnion fun b => (forests s n).image (List.cons b))

theorem forest_mem [DecidableEq B] (s : Finset B) (l : List B) {n} (h : l.length ≤ n)
    (k : ∀ b ∈ l, b ∈ s) : l ∈ forests s n := by
  induction n generalizing l with
  | zero => simp [forests,List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h)]
  | succ n ih =>
    cases l with
    | nil => exact Finset.mem_insert_self _ _
    | cons b l =>
      rw [forests]
      exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨b,k _ List.mem_cons_self,
        Finset.mem_image.mpr ⟨l,ih l (Nat.le_of_succ_le_succ h)
          (fun _ e => k _ (List.mem_cons_of_mem _ e)),rfl⟩⟩)

def trees (B : Type) [DecidableEq B] [Fintype B] : ℕ → Finset (Tree B)
  | 0 => ∅
  | n+1 => (Finset.univ.biUnion fun b : B =>
      (forests (trees B n) n).image (Tree.node b)).filter (fun t => vertices t ≤ n+1)

theorem tree_mem [DecidableEq B] [Fintype B] (t : Tree B) (n) :
    t ∈ trees B n ↔ vertices t ≤ n := by
  induction n generalizing t with
  | zero => cases t; simp [trees,vertices_node]
  | succ n ih =>
    rw [trees,Finset.mem_filter]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨a,l⟩ := t
    rw [vertices_node] at h
    have e : (l.map vertices).sum ≤ n := by omega
    refine Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨l,forest_mem _ _ ?_ ?_,rfl⟩⟩
    · have le := List.length_le_sum_of_one_le (l.map vertices) fun i hi => by
        obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hi
        rw [vertices_node]
        omega
      simpa only [List.length_map] using le.trans e
    exact fun i hi => (ih i).mpr ((budget_mem vertices hi).trans e)

theorem align_size {p : B → B → B → Prop} {t u v} (h : Aligned p t u v) :
    vertices t = vertices u := by
  induction h with
  | node l _ _ ih =>
    simp only [vertices_node,List.map_map]
    rw [List.map_congr_left (l := l) (f := vertices ∘ Prod.fst)
      (g := fun i : Tree B × Tree B × Tree B => vertices i.2.1) ih]
    rfl

def inListD (g : B → C) (l : List B) (q : C → Prop)
    (d : ∀ x ∈ l, Decidable (q (g x))) : Decidable (∀ x ∈ l.map g, q x) := by
  letI : DecidablePred (fun x : {x // x ∈ l} => q (g x.val)) := fun x => d x x.property
  exact decidable_of_iff (∀ x ∈ l.attach, q (g x.val)) (by simp)

def allD (f : B → C) (p : C → Prop) (test : ∀ a, Decidable (p (f a))) :
    ∀ t, Decidable (everywhere p (liftTree f t))
  | .node a l => by
    rw [liftTree,everywhere_node]
    letI := test a
    letI := inListD (liftTree f) l (everywhere p) (fun t _ => allD f p test t)
    infer_instance
termination_by t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption : _ ∈ l)
  simp only [Tree.node.sizeOf_spec]
  omega

variable [Fintype M] [DecidableEq M]

abbrev Demand (M : Type) [Fintype M] [DecidableEq M] := Finset (Col M)
abbrev Shape (M : Type) [Fintype M] [DecidableEq M] := Tree (Demand M)
abbrev tree := liftTree (sets (col (M := M)))
abbrev lo := sets (tree (M := M))

theorem tree_equiv : Function.Bijective (tree (M := M)) :=
  tree_bij ⟨sets_inj col_bij.1,sets_onto col_bij.2⟩

theorem mem_lo {t : Shape M} {L} : tree t ∈ lo L ↔ t ∈ L := by
  simp [lo,sets,tree_equiv.1.eq_iff]

instance (s : Demand M) : Decidable (sets col s).Nonempty :=
  decidable_of_iff s.Nonempty (by simp [sets])

instance (U V : Demand M) : Decidable (dominates (sets col U) (sets col V)) :=
  decidable_of_iff ((sets col U).Nonempty ∧ ∀ a ∈ U, ∃ b ∈ V, Color.below (col a) (col b))
    (by simp only [dominates,all_mem,ex_mem])

instance (u t : Shape M) : Decidable (Aligned (fun A B _ => dominates A B)
    (tree u) (tree t) (tree t)) :=
  alignD (sets col) _ (fun _ _ _ => inferInstance) u t t

instance (t : Shape M) : Decidable (everywhere Set.Nonempty (tree t)) :=
  allD (sets col) Set.Nonempty (fun _ => inferInstance) t

theorem valid_iff (k : ℕ) (L : Finset (Shape M)) :
    valid k (lo L) ↔ (∀ t ∈ L, vertices t ≤ k ∧ everywhere Set.Nonempty (tree t)) ∧
    ∀ t ∈ L, ∀ u ∈ trees (Demand M) k,
      Aligned (fun A B _ => dominates A B) (tree u) (tree t) (tree t) → u ∈ L := by
  unfold valid lo
  rw [all_mem,all_mem]
  simp only [tree,tree_size]
  constructor
  · exact fun h => ⟨h.1,fun t ht u _ hu => mem_lo.mp (h.2 t ht _ hu)⟩
  rintro ⟨h,g⟩
  refine ⟨h,?_⟩
  intro t ht v hv
  obtain ⟨u,rfl⟩ := tree_equiv.2 v
  have le := align_size hv
  simp only [tree,tree_size] at le
  exact mem_lo.mpr (g t ht u ((tree_mem _ _).mpr (le.trans_le (h t ht).1)) hv)

set_option synthInstance.maxSize 4096 in
instance (k) (L : Finset (Shape M)) : Decidable (valid k (lo L)) :=
  decidable_of_iff _ (valid_iff k L).symm

abbrev Down (M : Type) [Fintype M] [DecidableEq M] (k : ℕ) :=
  {L : Finset (Shape M) // valid k (lo L)}

variable {k : ℕ}

instance : Fintype (Down M k) :=
  Fintype.subtype ((trees (Demand M) k).powerset.filter (fun L => valid k (lo L))) (by
    intro L
    rw [Finset.mem_filter,Finset.mem_powerset,and_iff_right_iff_imp]
    intro h t ht
    exact (tree_mem _ _).mpr (((valid_iff _ _).mp h).1 _ ht).1)

def down (L : Down M k) := lo L.val

theorem down_inj : Function.Injective (down (M := M) (k := k)) :=
  fun _ _ h => Subtype.ext (sets_inj tree_equiv.1 h)

theorem down_onto {L : Lower M} (h : valid k L) : ∃ l : Down M k, down l = L := by
  classical
  let l := (trees (Demand M) k).filter fun t => tree t ∈ L
  have e : lo l = L := by
    ext t
    obtain ⟨u,rfl⟩ := tree_equiv.2 t
    rw [mem_lo,Finset.mem_filter,tree_mem]
    exact and_iff_right_of_imp fun hu => by simpa only [tree,tree_size] using (h.1 _ hu).1
  exact ⟨⟨l,e.symm ▸ h⟩,e⟩

end Codes
end Covering
