module

public import Covering.CyclicSound

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {M X : Type} {n k : ℕ} {w c : Sizes}

def push (r : Row M) (k g : ℕ) (L : Set (Br M k)) : Row M :=
  ⟨r.m,Function.update r.g k g,Function.update r.L k L⟩

theorem push_g (r : Row M) (k g : ℕ) (L : Set (Br M k)) :
    (push r k g L).g k=g := Function.update_self .. 

theorem push_l (r : Row M) (k g : ℕ) (L : Set (Br M k)) :
    (push r k g L).L k=L := Function.update_self ..

theorem push_prev (r : Row M) (k g : ℕ) (L : Set (Br M k)) {i} (h : i < k) :
    (push r k g L).g i = r.g i ∧ (push r k g L).L i=r.L i :=
  ⟨Function.update_of_ne h.ne ..,Function.update_of_ne h.ne ..⟩

variable [Monoid M] [Finite M]
abbrev C (M : Type) [Monoid M] [Finite M] (w c : Sizes) (n : ℕ) := Col (sorts M w c n)

def trim (a : C M w c (n+1)) : C M w c n := ⟨a.tag.1,a.data.1⟩

def lang (w c : Sizes) (n : ℕ) (E : D (sorts M w c n) (w n)) : Set (Br M n) :=
  {t | allowed (serves w c n) E t}

def row (w c : Sizes) : (n : ℕ) → C M w c n → Row M
  | 0,a => ⟨a.data,fun _ => 0,fun _ => ∅⟩
  | n+1,a => push (row w c n (trim a)) n a.tag.2.val (lang w c n a.data.2)

theorem row_g (a : C M w c (n+1)) : (row w c (n+1) a).g n=a.tag.2.val :=
  push_g .. 

theorem row_l (a : C M w c (n+1)) : (row w c (n+1) a).L n = lang w c n a.data.2 :=
  push_l ..

theorem row_prev (a : C M w c (n+1)) {i} (h : i < n) :
    (row w c (n+1) a).g i = (row w c n (trim a)).g i ∧
    (row w c (n+1) a).L i = (row w c n (trim a)).L i := push_prev _ _ _ _ h

theorem row_m (a : C M w c n) : (row w c n a).m = Grid.label M w c n a.data := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih (trim a)

theorem row_agree {a d : C M w c n} (e : a.tag = d.tag) :
    agree (row w c n a) (row w c n d) n := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k|rfl
    · rw [(row_prev a k).1,(row_prev d k).1]
      exact ih (congrArg Prod.fst e) _ k
    rw [row_g,row_g,e]

theorem row_sub {a d : C M w c n} (e : a.data ≤ d.data) :
    (row w c n a).m=(row w c n d).m ∧ ∀ i < n, (row w c n a).L i ⊆ (row w c n d).L i := by
  induction n with
  | zero => exact ⟨e,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    have k := ih (a := trim a) (d := trim d) e.1
    refine ⟨k.1,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|rfl
    · rw [(row_prev a g).2,(row_prev d g).2]
      exact k.2 _ g
    rw [row_l,row_l]
    exact fun _ m => allowed_mono e.2 m

omit [Monoid M] [Finite M] in
theorem load_eq {r s : Row M} {F G : Forests M} (m : r.m=s.m)
    (e : agree r s n) (eq : ∀ i < n, F i=G i) : load r F n=load s G n := by
  induction n with
  | zero => exact m
  | succ n ih =>
    rw [load,load,e n (by omega),eq n (by omega),ih (fun i hi => e i (by omega))
      (fun i hi => eq i (by omega))]

theorem read_iff (n) (a : C M w c n) (t) :
    supports (row w c n a) n t ↔ serves w c n a t := by
  induction n with
  | zero =>
    exact ⟨fun ⟨_,_,h⟩ => h,fun h => ⟨fun _ => [],fun _ z => False.elim (Nat.not_lt_zero _ z),h⟩⟩
  | succ n ih =>
    erw [serves,← ih (trim a)]
    constructor
    · rintro ⟨F,v,rfl⟩
      refine ⟨(row_g a).symm,⟨F,?_,?_⟩,?_⟩
      · intro i hi s hs
        rw [← (row_prev a hi).2]
        exact v i (by omega) _ hs
      · exact load_eq (G := F) (s := row w c (n+1) a) rfl
          (fun i h => (row_prev a h).1.symm) (fun _ _ => rfl)
      intro u hu
      have g := v n (by omega) u hu
      rw [row_l] at g
      exact g
    rintro ⟨e,⟨F,v,m⟩,k⟩
    let G := Function.update F n t.2.kids
    have l : ∀ i < n, G i=F i := fun i hi => Function.update_of_ne hi.ne ..
    have top : G n=t.2.kids := Function.update_self ..
    refine ⟨G,?_,?_⟩
    · intro i hi u hu
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · rw [(row_prev a h).2]
        rw [l _ h] at hu
        exact v _ h _ hu
      rw [row_l]
      exact k _ (top ▸ hu)
    have root := load_eq (r := row w c (n+1) a) (s := row w c n (trim a))
      rfl (fun i h => (row_prev a h).1) l
    rw [load,row_g,e,top,root,m]
    exact Prod.ext rfl (by change Tree.node t.2.root t.2.kids=t.2; cases t.2; rfl)

theorem split_weak {S : Sorts} {p : Col S → X → Prop} {f : X → X → X → Prop}
    (ih : ∀ a b d, times (S := S) a b d → ∀ x, p a x → ∃ y z, f x y z ∧ p b y ∧ p d z)
    {t u v z} (m : Weak (choiceAt p) z t) (h : Joined times t u v) :
    ∃ x y, Aligned f z x y ∧ Weak (choiceAt p) x u ∧ Weak (choiceAt p) y v := by
  induction m generalizing u v with
  | @hit a b l k e _ ind =>
    cases h with
    | node w _ lab _ =>
      obtain ⟨i,hi,ok⟩ := e
      obtain ⟨j,hj,d,hd,prod⟩ := lab i hi
      obtain ⟨x,y,q,hx,hy⟩ := ih _ _ _ prod _ ok
      obtain ⟨u,v,r,s,t⟩ := split_list (l := l) (p := Aligned f)
        (f := fun a => Weak (choiceAt p) a (.node _ (w.map fun i => i.2.1)))
        (g := fun a => Weak (choiceAt p) a (.node _ (w.map fun i => i.2.2)))
        (fun i hi => ind i hi (.node w (by assumption) lab (by assumption)))
      exact ⟨_,_,aligned_node q r,.hit ⟨_,hj,hx⟩ s,.hit ⟨_,hd,hy⟩ t⟩
  | skip e _ ind =>
    cases h with
    | node w _ _ kids =>
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
      obtain ⟨x,y,r,s,t⟩ := ind (kids i hi)
      exact ⟨_,_,r,.skip (List.mem_map.mpr ⟨_,hi,rfl⟩) s,.skip (List.mem_map.mpr ⟨_,hi,rfl⟩) t⟩

end
end Cyclic
end Covering
