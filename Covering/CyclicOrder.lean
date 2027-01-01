module

public import Covering.CyclicExtension

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) {n k l : ℕ} {w c : Sizes} {p : List (Row M)}

def fromGrid (M : Type) [Monoid M] [Finite M] (w c : Sizes) (i : ℕ) (L : Set (Br M i)) :=
  ∃ E, L = lang w c i E

def recorded (w c : Sizes) (T p : List (Row M)) (n : ℕ) (s : Row M) :=
  (∃ a : C M w c n, s=row w c n a) ∧ Derives (fromGrid M w c) I b T p n s

omit [Finite A] in
theorem forget {s T} (h : recorded I b w c T p n s) : Rule I b T p n s := by
  cases h.2 with
  | atom m => exact .atom m
  | weaken a b c d => exact .weaken a b c d
  | product a b c d e => exact .product a b c d e
  | low a _ b c => exact .low a trivial b c
  | high a _ b c => exact .high a trivial b c

def built (w c : Sizes) (n : ℕ) (p : List (Row M)) :=
  ∀ T, includesGrid I b w c n T → ∀ u s v, p=u++s::v → recorded I b w c T u n s

def ready (w c : Sizes) (n : ℕ) (r : Row M) :=
  ∀ p, built I b w c n p → ∃ q, built I b w c n q ∧ p ⊆ q ∧ r ∈ q

theorem append_rule (h : built I b w c n p) (s)
    (f : ∀ T, includesGrid I b w c n T → recorded I b w c T p n s) :
    built I b w c n (p++[s]) := by
  intro T inc u r v e
  cases v using List.reverseRecOn with
  | nil =>
    have a := List.append_inj e (by have len := congrArg List.length e; simp at len ⊢; omega)
    obtain rfl := a.1
    obtain rfl := List.cons.inj a.2 |>.1
    exact f T inc
  | append_singleton v z =>
    rw [← List.cons_append,← List.append_assoc] at e
    exact h T inc u r v (List.append_inj e (by have len := congrArg List.length e; simp at len ⊢; omega)).1

theorem add_one {r s} (hr : ready I b w c n r)
    (step : ∀ p, r ∈ p → ∀ T, includesGrid I b w c n T → recorded I b w c T p n s) :
    ready I b w c n s := by
  intro p hp
  obtain ⟨q,g,h,m⟩ := hr p hp
  exact ⟨_,append_rule I b g s (step q m),
    fun _ e => List.mem_append_left _ (h e),List.mem_append_right _ List.mem_cons_self⟩

theorem add_product {r s t} (rep : ∃ a : C M w c n, t=row w c n a) (hr : ready I b w c n r) (hs : ready I b w c n s)
    (a : agree r t n) (d : agree s t n) (law : factor n t r s) :
    ready I b w c n t := by
  intro p hp
  obtain ⟨q,g,h,m⟩ := hr p hp
  obtain ⟨u,f,k,z⟩ := hs q g
  exact ⟨_,append_rule I b f t (fun _ _ => ⟨rep,.product (k m) z a d law⟩),
    fun _ e => List.mem_append_left _ (k (h e)),List.mem_append_right _ List.mem_cons_self⟩

def previousRows (w c : Sizes) (n : ℕ) (s : Row M) :=
  ∀ a : C M w c n, ∀ x, (eval I b w c n 0).holds x a →
    ∀ i < n, raiseAt (row w c n a) s i → ready I b w c n (row w c n a)

def validGrid (w c : Sizes) (n : ℕ) := sufficient M w c n ∧
  ∀ k l, k+2+l=n → passes I b k l w c

theorem insertion_rule {x : Word A} (grid : validGrid I b w c (k+1+l))
    (a : C M w c (k+1)) (ha : (eval I b w c (k+1) l).holds x a)
    (s : Row M) (m : row w c (k+1+l) (full I b x (k+1) a l 0) ∈ p)
    (ins : Insertion (k+1+l) k (row w c (k+1+l) (full I b x (k+1) a l 0)) s
      {D | branch I b w c k l x D})
    (T) (inc : includesGrid I b w c (k+1+l) T) : Derives (fromGrid M w c) I b T p (k+1+l) s := by
  cases l with
  | zero =>
    exact .low m ⟨piAt I b w c k 0 x,rfl⟩ ins (bottom_test I b inc grid.1 _ ((true_label I b w c (k+1) 0 x a ha).trans
      (row_m a).symm))
  | succ l =>
    have side := grid.2 k l (by omega)
    have eq : k+1+(l+1)=k+2+l := by omega
    rw [eq] at inc ⊢
    rw (occs := .pos [1]) [eq] at ins
    exact .high m ⟨piAt I b w c k (l+1) x,rfl⟩ ins (upper_test I b x inc side a ha)

theorem use_old {x : Word A} (grid : validGrid I b w c (k+1+l))
    (a : C M w c (k+1+l)) (h : (eval I b w c (k+1+l) 0).holds x a)
    (prev : previousRows I b w c (k+1+l) (row w c (k+1+l) a))
    (d : C M w c (k+1)) (hd : (eval I b w c (k+1) l).holds x d)
    (z : C M w c (k+1)) (he : z=cut (k+1) l a)
    (e : z.tag.1=d.tag.1) (lt : d.tag.2.val < z.tag.2.val)
    (up : z.data.1 ≤ d.data.1)
    (how : z.data.2 ≤ d.data.2 ∨
      (x*x=x ∧ d.data*d.data=d.data ∧ z.data.2 ≤ d.data.2*piAt I b w c k l x*d.data.2)) :
    ready I b w c (k+1+l) (row w c (k+1+l) a) := by
  subst z
  let z := cut (k+1) l a
  let u := full I b x (k+1) d l 0
  let r := row w c (k+1+l) u
  let s := row w c (k+1+l) a
  have top := full_top I b x d l 0
  have tgt := cut_top (k+1) l a
  have old : (eval I b w c (k+1+l) 0).holds x u :=
    extend_true I b _ _ _ x d l 0 grid.1 (by rw [Nat.zero_add]; exact hd)
  have higher := row_sub (a := trim z) (d := trim d) up
  have same : s.m=r.m := tgt.1.trans (higher.1.trans top.1.symm)
  have increase : raiseAt r s k := by
    constructor
    · intro i hi
      exact (top.2.1 i (by omega)).trans (((row_prev d hi).1).trans
        ((row_agree (a := trim d) (d := trim z) e.symm i hi).trans
          (((row_prev z hi).1).symm.trans (tgt.2.1 i (by omega)).symm)))
    unfold s r u
    rw [top.2.1 k (by omega),tgt.2.1 k (by omega),row_g,row_g]
    exact lt
  have other : ∀ i < k+1+l, i ≠ k → s.L i ⊆ r.L i := by
    intro i hi ne
    rcases ne.lt_or_gt with h'|h'
    · unfold s r u
      rw [tgt.2.2 i (by omega),top.2.2 i (by omega),(row_prev d h').2,(row_prev (cut (k+1) l a) h').2]
      exact higher.2 i h'
    exact full_includes I b x d l 0 a h i h' hi
  have oldL : r.L k=lang w c k d.data.2 := (top.2.2 _ (by omega)).trans (row_l d)
  have newL : s.L k=lang w c k z.data.2 := (tgt.2.2 _ (by omega)).trans (row_l z)
  apply add_one I b (prev u x old k (by omega) increase)
  intro p mem T inc
  refine ⟨⟨a,rfl⟩,?_⟩
  rcases how with weak|⟨hx,idem,sub⟩
  · refine .weaken mem same (.inr ⟨k,by omega,increase⟩) ?_
    intro i hi
    by_cases f : i=k
    · subst i
      change s.L k ⊆ r.L k
      rw [oldL,newL]
      exact fun _ g => allowed_mono weak g
    exact other i hi f
  apply insertion_rule I b grid d hd _ mem _ T inc
  refine ⟨row_idem u (full_idem I b x hx d idem l 0),same,increase,other,?_⟩
  intro t ht
  change t ∈ s.L k at ht
  rw [newL] at ht
  obtain ⟨v,hv,y,hy,q⟩ := split_lang (split_serves k) sub t ht
  obtain ⟨i,hi,D,hD,g⟩ := split_lang (split_serves k) le_rfl v hv
  exact ⟨D,hD,i,oldL.symm ▸ hi,y,oldL.symm ▸ hy,v,q,g⟩

end
end Cyclic
end Covering
