module

public import Covering.GridLower

@[expose] public section
open Set Topology
namespace Covering
namespace Grid
open Classes Free Representatives Rooted

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (n j : ℕ) (w c : Sizes)
local notation "T" => positive b A j

theorem reach_root {X Y : Type} [PartialOrder X] (p : Y → X → Prop)
    {t u} (m : Weak p t u) (x) (h : (original X).above x u) :
    ∃ y, x ≤ y ∧ p t.root y ∧ ∃ v, vertices v ≤ vertices u ∧
      (original X).above y v ∧ ∀ s ∈ t.kids, Weak p s v := by
  induction m generalizing x with
  | @hit a z l k m kids _ =>
    rw [Frame.above] at h
    obtain ⟨y,e,eq,d⟩ := h
    obtain rfl : y=z := eq
    exact ⟨y,e,m,_,le_rfl,by rw [Frame.above]; exact ⟨y,le_rfl,rfl,d⟩,kids⟩
  | @skip z l t u hu _ ih =>
    rw [Frame.above] at h
    obtain ⟨y,e,_,k⟩ := h
    obtain ⟨a,f,g,v,sz,r⟩ := ih y (k _ hu)
    have sm : vertices u ≤ vertices (.node z l) := by
      rw [vertices_node]; exact (part_le hu).trans (Nat.le_add_left _ _)
    exact ⟨a,le_trans (show x ≤ y from e) f,g,v,sz.trans sm,r⟩

theorem middle (ok : sufficient M w c (n+1)) (x) (D : Tree (Req M n))
    (m : branch I b w c n j x D) :
    ∃ y, (T).compare.rel x y ∧ supported I b w c (n+1) j y (c n,D) := by
  have prev := previous_grid ok
  obtain ⟨u,sz,a,h⟩ := (branch_classes I b w c n j prev x D).mp m
  obtain ⟨z,e,⟨y,hy,root⟩,v,k,p,kids⟩ := reach_root _ h _ a
  subst z
  have good (t) (ht : t ∈ D.kids) : branch I b w c n j y t :=
    (branch_classes I b w c n j prev y t).mpr ⟨v,k.trans sz,p,kids t ht⟩
  have sup := stack I b n j y w c D.root D.kids root good (Fin.last _) (ok n (by omega))
  cases D
  exact ⟨y,(order (T) _ _).mp e,sup⟩

def joinedRoot (n : ℕ) (mid : Req M n) (s r : Req M (n+1)) :=
  s.2 = Tree.node mid [r.2]

theorem keep_root (ok : sufficient M w c (n+1)) (x y)
    (A' : Space (T) → Mark (Col (sorts M w c n)))
    (eqA : ∀ z, (A' z).val = (eval I b w c n (j+1)).marked (T) z)
    (P : Tree (Mark (Col (sorts M w c n))))
    (atY : atClass A' (point (T) y) P)
    (root : P.root=A' (point (T) y))
    (eqn : theta A' (point (T) y) = {u | Weak dom u P})
    (incl : (A' (point (T) x)).val ⊆ (A' (point (T) y)).val)
    (sub : theta A' (point (T) x) ⊆ theta A' (point (T) y))
    (fit : vertices P ≤ w n)
    (mid : Req M n) (sup : supported I b w c n (j+1) y mid)
    (a : Col (sorts M w c n)) (ha : (eval I b w c n (j+1)).holds x a)
    (r) (hr : serves w c (n+1) ⟨(a.tag,Fin.last _),(a.data,piAt I b w c n j x)⟩ r) :
    ∃ s, joinedRoot n mid s r ∧ supported I b w c (n+1) j y s := by
  let p := fun r a => serves (M := M) w c n a r
  have eqp : atVertex I b w c n j = readsAt A' p := by
    funext u z
    apply propext
    change _ ↔ ∃ i ∈ (A' z).val, p u i
    rw [eqA]
    exact ⟨fun ⟨v,e,i,h,k⟩ => ⟨i,⟨v,e,h⟩,k⟩,fun ⟨i,⟨v,e,h⟩,k⟩ => ⟨v,e,i,h,k⟩⟩
  have prev := previous_grid ok
  rw [serves] at hr
  have old : readsAt A' p r.2.root (point (T) x) := by
    rw [← eqp]; exact ⟨x,rfl,a,ha,hr.2.1⟩
  have kids (t) (ht : t ∈ r.2.kids) :
      ∃ u, (original _).above (point (T) x) u ∧ Weak (readsAt A' p) t u := by
    obtain ⟨u,_,h,k⟩ := (branch_classes I b w c n j prev x t).mp (hr.2.2 t ht)
    rw [← eqp]; exact ⟨u,h,k⟩
  obtain ⟨u,sz,h,k⟩ := merge_at A' p (fun _ _ _ m z => serves_mono _ m z)
    atY root eqn incl sub old kids
  have hnode (t : Tree (Req M n)) (kt : Weak (readsAt A' p) (Tree.node t.root t.kids) u) :
      Weak (readsAt A' p) t u := by
    have e : Tree.node t.root t.kids = t := by cases t; rfl
    rwa [e] at kt
  let r2 : Tree (Req M n) := r.2
  have perm : branch I b w c n j y r2 := by
    rw [branch_classes I b w c n j prev,eqp]
    exact ⟨u,sz.trans_le fit,h,hnode r2 k⟩
  exact ⟨linked (c n) mid [r2],rfl,stack I b n j y w c mid _ sup
    (by simp only [List.forall_mem_singleton]; exact perm) (Fin.last _) (ok n (by omega))⟩

end Grid
end Covering
