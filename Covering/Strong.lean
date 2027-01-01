module

public import Covering.Evaluate

@[expose] public section
open Set
namespace Covering
namespace Codes
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
variable {X M A : Type}

def budget (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => 1+n*budget n k

theorem budget_pos (n k : ℕ) : 0 < budget n k := by
  cases k <;> rw [budget] <;> omega

variable [Fintype X] (G : Frame X (Color M))
def bound (X : Type) [Fintype X] := budget (Fintype.card X) (Fintype.card X)

theorem sum_bound (l : List ℕ) (n : ℕ) (h : ∀ i ∈ l, i ≤ n) :
    l.sum ≤ l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih h.2) h.1

theorem unroll_size (k : ℕ) (s : X) :
    vertices (decorated G (unroll G k s)) ≤ budget (Fintype.card X) k := by
  induction k generalizing s with
  | zero => simp [unroll,decorated,vertices_node,budget]
  | succ k ih =>
    rw [unroll,decorated,vertices_node,budget]
    apply Nat.add_le_add_left
    simp only [List.map_map]
    have le := sum_bound
      ((successors G s).toList.map (vertices ∘ decorated G ∘ unroll G k))
      (budget (Fintype.card X) k) (by
        intro i hi
        obtain ⟨q,_,rfl⟩ := List.mem_map.mp hi
        exact ih q)
    rw [List.length_map,Finset.length_toList] at le
    exact le.trans (Nat.mul_le_mul_right _ (Finset.card_le_univ _))

omit [Fintype X] in
theorem decorated_size (t : Tree X) : vertices (decorated G t) = vertices t := by
  apply Tree.pieces_induction (P := fun u => vertices (decorated G u) = vertices u) t
  intro a l _ ih
  simp only [decorated,vertices_node,List.map_map]
  rw [List.map_congr_left (l := l) (f := vertices ∘ decorated G) (g := vertices) ih]

variable [Fintype M] [DecidableEq M] [DecidableEq X] [Monoid M]
variable (atoms : Set M) (alph : M → Set A) (U : Finset M)

/-- Testing every bounded increasing tree removes any dependence on the order
used to list the strict successors of a state. -/
def strong (k : ℕ) :=
  Nonempty X ∧ bound X ≤ k ∧ (∀ x, ∃ a, G.allows x a) ∧ G.Weakening Color.below ∧
  (∀ x y, G.rel x y → G.rel y x → x=y) ∧
  (∀ x a, G.allows x a → ∀ t ∈ trees X k, increasing G x t →
    ∃ L, Table atoms alph G k a L ∧ decorated G t ∈ L) ∧
  U.Nonempty ∧ ∃ a L, Table atoms alph G k a L ∧ (U : Set M) ∈ a.upper.val

variable {G atoms alph U}
omit [Fintype M] [DecidableEq M] in
theorem strong_sound {k} (h : strong G atoms alph U k) :
    certificate atoms alph G k (U : Set M) := by
  obtain ⟨n,hk,p,w,anti,c,u,q⟩ := h
  refine ⟨⟨n,(budget_pos _ _).trans_le hk,p,w,anti,
    fun x => (unroll_size G _ x).trans hk⟩,?_,u,q⟩
  intro s a ha
  apply c s a ha _ _ (unroll_inc _ _ (G.refl _))
  rw [tree_mem,← decorated_size G]
  exact (unroll_size G _ s).trans hk

variable (G) [InspectFrame G]

def incD : ∀ s t, Decidable (increasing G s t)
  | s, .node a l => by
    rw [increasing]
    letI : Decidable (∀ t ∈ l, increasing G a t) :=
      @decidable_of_iff _ (∀ t ∈ l.map id, increasing G a t) (by rw [List.map_id])
        (inListD id l (increasing G a) (fun t _ => incD a t))
    infer_instance
termination_by _ t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption : _ ∈ l)
  simp only [Tree.node.sizeOf_spec]
  omega

def label (x : X) : Demand M := Finset.univ.filter fun a => G.allows x (col a)

omit [Fintype X] [DecidableEq X] [Monoid M] in
theorem label_spec (x : X) : sets col (label G x) = {a | G.allows x a} := by
  ext a
  obtain ⟨b,rfl⟩ := col_bij.2 a
  simp [sets,label,col_bij.1.eq_iff]

omit [Fintype X] [DecidableEq X] [Monoid M] in
theorem decorated_spec (t : Tree X) : tree (liftTree (label G) t) = decorated G t := by
  apply Tree.pieces_induction (P := fun u => tree (liftTree (label G) u) = decorated G u) t
  intro a l _ ih
  simp only [tree,liftTree,decorated,label_spec,List.map_map]
  exact congrArg (Tree.node _) (List.map_congr_left (fun t ht => ih t ht))

instance (s t) : Decidable (increasing G s t) := incD G s t

instance (t : Tree X) {k} (L : Down M k) : Decidable (decorated G t ∈ down L) :=
  decidable_of_iff (liftTree (label G) t ∈ L.val) (by rw [← decorated_spec]; exact mem_lo.symm)

variable (atoms alph U)

omit [Fintype X] [DecidableEq X] [InspectFrame G] in
theorem record_ex {k a} (p : Lower M → Prop) :
    (∃ L, Table atoms alph G k a L ∧ p L) ↔
    ∃ l : Down M k, Table atoms alph G k a (down l) ∧ p (down l) := by
  constructor
  · rintro ⟨L,h,q⟩
    obtain ⟨l,rfl⟩ := down_onto (table_valid h)
    exact ⟨l,h,q⟩
  exact fun ⟨_,h,q⟩ => ⟨_,h,q⟩

variable [DecidablePred (fun m => m ∈ atoms)] [∀ m n, Decidable (alph m=alph n)]

instance strongD (k : ℕ) : Decidable (strong G atoms alph U k) :=
  decidable_of_iff
    (0 < Fintype.card X ∧ bound X ≤ k ∧ (∀ x, ∃ a : Col M, G.allows x (col a)) ∧
    (∀ x (a b : Col M), G.allows x (col a) → Color.below (col b) (col a) → G.allows x (col b)) ∧
    (∀ x y, G.rel x y → G.rel y x → x=y) ∧
    (∀ x (a : Col M), G.allows x (col a) → ∀ t ∈ trees X k, increasing G x t →
      ∃ l : Down M k, Table atoms alph G k (col a) (down l) ∧ decorated G t ∈ down l) ∧
    U.Nonempty ∧ ∃ a : Col M, ∃ l : Down M k, Table atoms alph G k (col a) (down l) ∧
      (U : Set M) ∈ (fam a.2.1).val) (by
    simp only [strong,Frame.Weakening,Fintype.card_pos_iff,(col_bij (M := M)).2.exists,(col_bij (M := M)).2.forall,record_ex]
    rfl)

end Codes
end Covering
