module

public import Covering.GridBranchTransfer

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Dictionary

variable {M : Type} {n t B : ℕ}

theorem at_absent {i} (h : n ≤ i) (a : Req M n) : atMost i B n a := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [atMost]
    refine ⟨fun e => False.elim (by omega),?_⟩
    have all (u : Tree (Req M n)) : everywhere (atMost i B n) u := by
      apply Tree.pieces_induction (P := everywhere (atMost i B n)) u
      intro x l _ it
      rw [everywhere_node]
      exact ⟨ih (by omega) x,it⟩
    exact all _

theorem next_bound {Z : ℕ} (le : B ≤ Z) {r : Req M n} (h : limited t B n r)
    (m : atMost t Z n r) : limited (t+1) Z n r := by
  intro i
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with k|k
  · exact bound_raise le _ _ _ (h ⟨i.val,k⟩)
  rw [k]
  exact m

theorem reset {Z} (cut : t ≤ n) (le : B ≤ Z) (i h : ℕ) (a b : Tree (Req M n))
    (small : i ≤ Z) (fixed : Sync (move t n) a b)
    (low : everywhere (within (cap Z) n) a)
    (old : limited t B (n+1) (M := M) (h,b))
    (drop : ¬ limited (t+1) Z (n+1) (M := M) (h,b)) :
    move t (n+1) (M := M) (i,a) (h,b) := by
  have less := sync_mono (q := keep t n) (fun _ _ m => m.2) fixed
  have bad : ¬ atMost t Z (n+1) (M := M) (h,b) := fun l => drop (next_bound le old l)
  refine ⟨⟨sync_mono (q := safe n) (fun _ _ m => m.1) fixed,?_⟩,fun e => False.elim (by omega),less⟩
  rcases Nat.lt_or_eq_of_le cut with lt|eq
  · exact .inr ⟨t,lt,Z,less,all_mono (full_at t n) low,
      fun k => bad ⟨fun e => False.elim (lt.ne e),k⟩⟩
  subst t
  refine .inl ⟨sync_eq (keep_all le_rfl) less,?_⟩
  by_contra no
  apply bad
  refine ⟨fun _ => by change h ≤ Z; omega,?_⟩
  apply Tree.pieces_induction (P := everywhere (atMost n Z n)) b
  intro r l _ ih
  rw [everywhere_node]
  exact ⟨at_absent le_rfl r,ih⟩

variable {A : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (n j : ℕ)

/-- Transfer all local requests of a skeleton simultaneously. The root
and its children use the same bound, independent of their number. -/
theorem change_skeleton (t B) (ih : transfers I b n (j+1) t B) (y : Word A) :
    ∃ (V : Set (Word A)) (C : ℕ), IsOpen V ∧ y ∈ V ∧
      ∀ x ∈ V, ∀ w d, sufficient M w d (n+1) → ∀ r : Req M (n+1),
        limited t B (n+1) r → supported I b w d (n+1) j x r →
        ∃ u : Tree (Req M n), Sync (move t n) u r.2 ∧ everywhere (within (cap C) n) u ∧
          supported I b w d n (j+1) y u.root ∧ ∀ a ∈ u.kids, branch I b w d n j y a := by
  obtain ⟨V,C,o,m,f⟩ := ih y
  obtain ⟨U,D,p,k,g⟩ := branch_transfer I b n j t B ih y
  refine ⟨V ∩ U,max C D,o.inter p,⟨m,k⟩,?_⟩
  intro x hx w d ok r h s
  have q := previous_grid ok
  obtain ⟨a,ha,hs⟩ := s
  have l := (eval I b w d n (j+1)).project_step _ (all_laws b j)
    a.tag.1 a.tag.2 x a.data.1 a.data.2 ha
  have lim : everywhere (limited t B n) r.2 :=
    (all_quant (p := fun i : Fin t => atMost i.val B n) _).mp fun i => (h i).2
  rw [serves] at hs
  have hnode (t : Tree (Req M n)) :
      ∃ (z : Req M n) (kids : List (Tree (Req M n))), t = .node z kids := by
    cases t with
    | node z kids => exact ⟨z,kids,rfl⟩
  obtain ⟨z,kids,e⟩ := hnode r.2
  rw [e,everywhere_node] at lim
  have hs : a.tag.2.val = r.1 ∧ serves w d n ⟨a.tag.1,a.data.1⟩ z ∧
      ∀ t ∈ kids, allowed (serves w d n) a.data.2 t := by
    erw [e] at hs; exact hs
  obtain ⟨z',hz,hb,hr⟩ := f x hx.1 w d q z lim.1 ⟨_,l.1,hs.2.1⟩
  have child (v) (hv : v ∈ kids) := g x hx.2 w d q v (lim.2 v hv)
    (allowed_mono l.2 (hs.2.2 v hv))
  obtain ⟨ls,he,info⟩ := select_children kids (fun u v => Sync (move t n) u v ∧
    everywhere (within (cap D) n) u ∧ branch I b w d n j y u) child
  refine ⟨.node z' (ls.map Prod.fst),?_,?_,hr,?_⟩
  · rw [e,← he]; exact .node hz ls fun a h => (info a h).1
  · rw [everywhere_node]
    refine ⟨full_raise (le_max_left _ _) _ _ hb,?_⟩
    intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact all_mono (full_raise (le_max_right _ _) n) (info a ha).2.1
  · intro v hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
    exact (info a ha).2.2

theorem boundary (B : ℕ) : transfers I b n j n B := by
  intro y
  obtain ⟨V,o,m,h⟩ := bounded_persistence I b n j (cap B) y
  refine ⟨V,B,o,m,?_⟩
  intro x hx w d _ a k s
  have g := limited_full le_rfl a k
  exact ⟨a,⟨safe_self _ _,keep_self _ _ _⟩,g,h x hx w d a g s⟩

theorem transfer_step (t B) (cut : t ≤ n) (ih : transfers I b n (j+1) t B)
    (more : ∀ Z, transfers I b (n+1) j (t+1) Z) :
    transfers I b (n+1) j t B := by
  classical
  intro y
  obtain ⟨V,C,o,m,k⟩ := change_skeleton I b n j t B ih y
  obtain ⟨H,bound⟩ := uniform_grade I b n j y (cap C)
  let Z := max B (max H C)
  obtain ⟨U,L,p,r,g⟩ := more Z y
  refine ⟨V ∩ U,max Z L,o.inter p,⟨m,r⟩,?_⟩
  intro x hx w d ok a h s
  by_cases small : limited (t+1) Z (n+1) a
  · obtain ⟨v,hv,e,l⟩ := g x hx.2 w d ok a small s
    exact ⟨v,⟨hv.1,less_fixed (Nat.le_succ _) _ _ hv.2⟩,full_raise (le_max_right _ _) _ _ e,l⟩
  obtain ⟨u,sy,lo,atRoot,branches⟩ := k x hx.1 w d ok a h s
  let i := min (d n) H
  have il : i ≤ Z := (min_le_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have up : C ≤ Z := (le_max_right _ _).trans (le_max_right _ _)
  have low := all_mono (full_raise up n) lo
  have change := reset cut (le_max_left _ _) i a.1 u a.2 il sy low h small
  refine ⟨(i,u),change,full_raise (le_max_left _ _) _ _ ⟨il,low⟩,?_⟩
  cases u with
  | node z l =>
    rw [everywhere_node] at lo
    exact bound w d (ok n (Nat.lt_succ_self _)) z l lo.1 lo.2 atRoot branches i le_rfl
      (min_le_left _ _)

/-- Lemma 8.2. The t highest positions are frozen, including all their
occurrences off the longest path. The case t=n freezes the whole request. -/
theorem safe_transfer : ∀ t ≤ n, ∀ B, transfers I b n j t B := by
  induction n generalizing j with
  | zero =>
    intro t h B
    obtain rfl : t=0 := by omega
    exact boundary I b 0 j B
  | succ n ih =>
    intro t ht
    exact Nat.decreasingInduction (motive := fun k _ => ∀ B, transfers I b (n+1) j k B)
      (fun k hk next B => transfer_step I b n j k B (by omega) (ih (j+1) k (by omega) B) next)
      (boundary I b (n+1) j) ht

end Grid
end Covering
