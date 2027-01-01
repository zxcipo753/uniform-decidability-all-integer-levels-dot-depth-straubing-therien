module

public import Covering.CyclicWeight

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {M : Type} {k n : ℕ}

structure Row (M : Type) where
  m : M
  g : ℕ → ℕ
  L : ∀ i, Set (Br M i)

def load (r : Row M) (F : Forests M) : (n : ℕ) → Req M n
  | 0 => r.m
  | n+1 => linked (r.g n) (load r F n) (F n)

def valid (r : Row M) (F : Forests M) (n : ℕ) :=
  ∀ i < n, ∀ t ∈ F i, t ∈ r.L i

def supports (r : Row M) (n : ℕ) (a : Req M n) :=
  ∃ F, valid r F n ∧ load r F n = a

def small (F : Forests M) (k : ℕ) (t : Br M k) :=
  pathMax (rank k) t ≤ peak (pathMax (rank k)) (F k) ∧
    ∀ i, largest (high i k) t ≤ peak (largest (high i k)) (F k)

def inside (G F : Forests M) (n : ℕ) := ∀ i < n, ∀ t ∈ G i, small F i t

theorem small_mem {F : Forests M} {t : Br M k} (h : t ∈ F k) : small F k t :=
  ⟨in_peak _ h,fun _ => in_peak _ h⟩

theorem self_inside (F : Forests M) (n) : inside F F n :=
  fun _ _ _ h => small_mem h

variable {r s : Row M} {G F : Forests M}

def agree (r s : Row M) (n : ℕ) := ∀ i < n, r.g i = s.g i

def raiseAt (r s : Row M) (k : ℕ) := agree r s k ∧ r.g k < s.g k

theorem high_le (eq : agree r s n) (sub : inside G F n) (i : ℕ) :
    high i n (load r G n) ≤ high i n (load s F n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [high_succ,high_succ]
    split
    · exact (eq _ (Nat.lt_succ_self n)).le
    change largest (high i n) (Tree.node (load r G n) (G n)) ≤
      largest (high i n) (Tree.node (load s F n) (F n))
    rw [largest_node,largest_node,peak_id,peak_id]
    exact max_le_max (ih (fun j hj => eq j (by omega)) (fun j hj => sub j (by omega)))
      (peak_le.mpr fun _ ht => (sub n (by omega) _ ht).2 i)

theorem higher_le (eq : agree r s n) (sub : inside G F (n+1)) :
    toLex (fun i : Fin n => largest (high i.val n) (load r G (n+1)).2) ≤
    toLex (fun i : Fin n => largest (high i.val n) (load s F (n+1)).2) := by
  apply Pi.toLex_monotone
  intro i
  dsimp only
  change largest (high i.val n) (Tree.node (load r G n) (G n)) ≤
    largest (high i.val n) (Tree.node (load s F n) (F n))
  rw [largest_node,largest_node,peak_id,peak_id]
  exact max_le_max (high_le eq (fun j hj => sub j (by omega)) i.val)
    (peak_le.mpr fun _ ht => (sub n (by omega) _ ht).2 i.val)

theorem path_le (sub : inside G F (n+1))
    (h : rank n (load r G n) ≤ rank n (load s F n)) :
    pathMax (rank n) (load r G (n+1)).2 ≤ pathMax (rank n) (load s F (n+1)).2 := by
  change pathMax (rank n) (Tree.node (load r G n) (G n)) ≤
    pathMax (rank n) (Tree.node (load s F n) (F n))
  rw [pathMax_node,pathMax_node,peak_id,peak_id]
  exact add_le_add (Finsupp.Colex.single_le_iff.mpr h)
    (peak_le.mpr fun _ ht => (sub n (by omega) _ ht).1)

theorem copies (eq : agree r s n) (sub : inside G F n) :
    rank n (load r G n) ≤ rank n (load s F n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have e : agree r s n := fun j hj => eq j (by omega)
    apply rank_le (path_le sub (ih e fun j hj => sub j (by omega)))
    exact Prod.Lex.le_iff.mpr ((higher_le e sub).lt_or_eq.imp_right
      fun h => ⟨h,(eq n (by omega)).le⟩)

theorem promote_here (eq : raiseAt r s n) (sub : inside G F (n+1)) :
    rank (n+1) (load r G (n+1)) < rank (n+1) (load s F (n+1)) := by
  have m := path_le sub (copies eq.1 (fun j hj => sub j (by omega)))
  rw [rank,rank]
  apply Prod.Lex.lt_iff.mpr
  rcases m.lt_or_eq with h|h
  · exact .inl h
  exact .inr ⟨h,Prod.Lex.lt_iff.mpr ((higher_le eq.1 sub).lt_or_eq.imp_right
    fun e => ⟨e,eq.2⟩)⟩

theorem promote (lt : k < n) (eq : raiseAt r s k) (sub : inside G F n) :
    rank n (load r G n) < rank n (load s F n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : k=n
    · subst k; exact promote_here eq sub
    have h := ih (by omega) (fun j hj => sub j (by omega))
    apply rank_lt
    change pathMax (rank n) (Tree.node (load r G n) (G n)) <
      pathMax (rank n) (Tree.node (load s F n) (F n))
    rw [pathMax_node,pathMax_node,peak_id,peak_id]
    exact add_lt_add_of_lt_of_le (Finsupp.Colex.single_lt_iff.mpr h)
      (peak_le.mpr fun _ ht => (sub n (by omega) _ ht).1)

theorem middle_lt {D : Br M k} (h : small F k D) (s : Row M) (g) :
    rank (k+1) (g,D) < rank (k+1) (load s F (k+1)) := by
  apply rank_lt
  change pathMax (rank k) D < pathMax (rank k) (Tree.node (load s F k) (F k))
  rw [pathMax_node,peak_id]
  exact h.1.trans_lt (lt_add_of_pos_left _ (chip_pos _))

/-- Replace the original predecessor root by the new root and its single
retained child. Lower forests are moved with the full safe relation. -/
def joinAt (k : ℕ) (D : Br M k) : (l : ℕ) → Req M (k+2+l) → Req M (k+2+l) → Prop
  | 0, a,b => ∃ g, a.2 = Tree.node (g,D) [b.2]
  | l+1,a,b => joinAt k D l a.2.root b.2.root ∧
      List.Forall₂ (Sync (change (k+2+l))) a.2.kids b.2.kids

theorem moved_peak {a b : List (Br M n)}
    (h : List.Forall₂ (Sync (change n)) a b) :
    peak (pathMax (rank n)) a ≤ peak (pathMax (rank n)) b := by
  apply peak_le.mpr
  intro t ht
  have ex : ∃ u ∈ b, Sync (change n) t u := by
    induction h with
    | nil => contradiction
    | cons h _ ih =>
      rcases List.mem_cons.mp ht with rfl|m
      · exact ⟨_,List.mem_cons_self,h⟩
      obtain ⟨u,k,e⟩ := ih m
      exact ⟨u,List.mem_cons_of_mem _ k,e⟩
  obtain ⟨u,hu,sy⟩ := ex
  exact (sync_path _ (change_le n) sy).trans (in_peak _ hu)

theorem joined_lt {l} (eq : raiseAt r s k) (sub : inside G F (k+2+l))
    {D : Br M k} (h : small F k D) {a} (m : joinAt k D l a (load r G (k+2+l))) :
    rank (k+2+l) a < rank (k+2+l) (load s F (k+2+l)) := by
  induction l with
  | zero =>
    obtain ⟨g,e⟩ := m
    have two := replace_two (middle_lt h s g)
      (promote_here eq (G := G) (fun j hj => sub j (by omega)))
    apply rank_lt
    let a2 : Br M (k+1) := a.2
    let gd : Req M (k+1) := (g, D)
    have e' : a2 = Tree.node gd [Tree.node (load r G (k+1)) (G (k+1))] := e
    change pathMax (rank (k+1)) a2 <
      pathMax (rank (k+1)) (Tree.node (load s F (k+1)) (F (k+1)))
    rw [e',pathMax_node (rank (k+1)) gd [Tree.node (load r G (k+1)) (G (k+1))],
      pathMax_node (rank (k+1)) (load s F (k+1)) (F (k+1)),peak_id,peak_id]
    have p {X Y : Type} [LinearOrder Y] [OrderBot Y] (f : X → Y) (x : X) :
        peak f [x] = f x := by
      classical
      simp [peak]
    rw [p,pathMax_node (rank (k+1)) (load r G (k+1)) (G (k+1)),peak_id,← add_assoc]
    exact add_lt_add_of_lt_of_le two
      (peak_le.mpr fun _ ht => (sub (k+1) (by omega) _ ht).1)
  | succ l ih =>
    rw [joinAt] at m
    have u := ih (fun j hj => sub j (by omega)) m.1
    apply rank_lt
    let a2 : Br M (k+2+l) := a.2
    change pathMax (rank (k+2+l)) a2 <
      pathMax (rank (k+2+l)) (Tree.node (load s F (k+2+l)) (F (k+2+l)))
    rw [path_node (rank (k+2+l)) a2,
      pathMax_node (rank (k+2+l)) (load s F (k+2+l)) (F (k+2+l)),peak_id]
    exact add_lt_add_of_lt_of_le (Finsupp.Colex.single_lt_iff.mpr u)
      ((moved_peak m.2).trans (peak_le.mpr fun _ ht => (sub (k+2+l) (by omega) _ ht).1))

end
end Cyclic
end Covering
