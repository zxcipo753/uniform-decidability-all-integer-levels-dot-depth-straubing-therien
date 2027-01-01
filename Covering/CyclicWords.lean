module

public import Covering.CyclicProduct

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) {k n j : ℕ} {x y : Word A}

abbrev can (k j : ℕ) := (wordsFor b j (Grid.realizes I b k (j+1))).above

def here (k j : ℕ) (x : Word A) (t : Br M k) :=
  Grid.realizes I b k (j+1) x t.root ∧ ∀ u ∈ t.kids, can I b k j x u

theorem can_iff (t : Br M k) :
    can I b k j x t ↔ ∃ y, (positive b A j).compare.rel x y ∧ here I b k j y t := by
  cases t
  unfold can here
  rw [Frame.above]
  rfl

theorem can_closed (t : Br M k)
    (h : ∀ a, IsClosed {x | Grid.realizes I b k (j+1) x a}) :
    IsClosed {x | can I b k j x t} := by
  apply Tree.pieces_induction (P := fun u => IsClosed {x | can I b k j x u}) t
  intro a l _ ih
  simp only [can,Frame.above]
  apply closed_some
  exact ((positive b A j).compare.closed_rel continuous_fst continuous_snd).inter
    (((h a).inter (closed_all fun u => closed_all fun hu => ih u hu)).preimage continuous_snd)

theorem real_closed (k j) (a) : IsClosed {x | Grid.realizes I b k j x a} := by
  induction k generalizing j with
  | zero => exact (I.fiber a).isClosed
  | succ k ih =>
    simp only [Grid.realizes]
    exact (ih _ _).inter (closed_all fun t => closed_all fun _ => can_closed I b t (ih _))

theorem can_times {t u v : Br M k} (e : mult k t u v)
    (ih : ∀ {a c d x y}, mulR k a c d → Grid.realizes I b k (j+1) x c →
      Grid.realizes I b k (j+1) y d → Grid.realizes I b k (j+1) (x*y) a)
    (f : can I b k j x u) (g : can I b k j y v) : can I b k j (x*y) t := by
  induction e generalizing x y with
  | node l m _ ind =>
    unfold can at f g ⊢
    rw [Frame.above] at f g ⊢
    obtain ⟨p,hp,ha,hk⟩ := f
    obtain ⟨q,hq,hb,hl⟩ := g
    refine ⟨p*q,(all_laws b j).mul hp hq,ih m ha hb,?_⟩
    intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact ind i hi (hk _ (List.mem_map.mpr ⟨_,hi,rfl⟩)) (hl _ (List.mem_map.mpr ⟨_,hi,rfl⟩))

theorem real_times (k j) {t u v : Req M k} (e : mulR k t u v)
    (f : Grid.realizes I b k j x u) (g : Grid.realizes I b k j y v) :
    Grid.realizes I b k j (x*y) t := by
  induction k generalizing x y j with
  | zero =>
    change I.μ (x*y) = t
    exact (I.mul x y).trans ((congrArg₂ (· * ·) f g).trans (Eq.symm e))
  | succ k ih =>
    have hnode (w : Tree (Req M k)) :
        ∃ (r : Req M k) (ch : List (Tree (Req M k))), w = .node r ch := by
      cases w with | node r ch => exact ⟨r,ch,rfl⟩
    let t2 : Br M k := t.2
    let u2 : Br M k := u.2
    let v2 : Br M k := v.2
    obtain ⟨a,l,m⟩ := hnode t2
    obtain ⟨c,s,p⟩ := hnode u2
    obtain ⟨d,z,q⟩ := hnode v2
    have e' : t.1 = u.1 ∧ t.1 = v.1 ∧ Aligned (mulR k) t2 u2 v2 := e
    rw [m,p,q,Codes.node_iff] at e'
    have f' : Grid.realizes I b k (j+1) x u2.root ∧ ∀ r ∈ u2.kids, can I b k j x r := by
      rw [Grid.realizes] at f; exact f
    have g' : Grid.realizes I b k (j+1) y v2.root ∧ ∀ r ∈ v2.kids, can I b k j y r := by
      rw [Grid.realizes] at g; exact g
    rw [p] at f'
    rw [q] at g'
    rw [Grid.realizes]
    change Grid.realizes I b k (j+1) (x*y) t2.root ∧ ∀ r ∈ t2.kids, can I b k j (x*y) r
    rw [m]
    refine ⟨ih _ e'.2.2.1 f'.1 g'.1,?_⟩
    obtain ⟨w,rfl,rfl,rfl,r⟩ := e'.2.2.2
    intro r' hr'
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr'
    exact can_times I b (r i hi) (fun e a b => ih _ e a b)
      (f'.2 _ (List.mem_map.mpr ⟨_,hi,rfl⟩)) (g'.2 _ (List.mem_map.mpr ⟨_,hi,rfl⟩))

theorem combine {t u v : Br M k} (e : mult k t u v)
    (f : can I b k j x u) (g : can I b k j y v) : can I b k j (x*y) t :=
  can_times I b e (fun h a c => real_times I b k (j+1) h a c) f g

theorem can_change {t u : Br M k} (e : Sync (change k) t u)
    (ih : ∀ {a d x}, change k a d → Grid.realizes I b k (j+1) x a → Grid.realizes I b k (j+1) x d)
    (f : can I b k j x t) : can I b k j x u := by
  induction e generalizing x with
  | node h l _ ind =>
    unfold can at f ⊢
    rw [Frame.above] at f ⊢
    obtain ⟨y,hy,ha,hk⟩ := f
    refine ⟨y,hy,ih h ha,?_⟩
    intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    exact ind i hi (hk _ (List.mem_map.mpr ⟨_,hi,rfl⟩))

theorem real_change (k j) {t u : Req M k} (e : change k t u)
    (f : Grid.realizes I b k j x t) : Grid.realizes I b k j x u := by
  induction k generalizing x j with
  | zero => exact (show t=u from e) ▸ f
  | succ k ih =>
    rw [change_succ] at e
    rw [Grid.realizes] at f ⊢
    generalize t.2 = T at f e
    generalize u.2 = U at e ⊢
    cases e.1 with
    | node h l sy =>
      refine ⟨ih _ h f.1,?_⟩
      intro s hs
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
      exact can_change I b (sy i hi) (fun m g => ih _ m g) (f.2 _ (List.mem_map.mpr ⟨_,hi,rfl⟩))

def levelAt (n i : ℕ) := n-(i+1)

def holds (n i : ℕ) := can I b i (levelAt n i)

theorem load_iff (r : Row M) (F : Forests M) (m j : ℕ) (he : n=m+j) :
    Grid.realizes I b m j x (load r F m) ↔
      I.μ x=r.m ∧ ∀ i < m, ∀ t ∈ F i, holds I b n i x t := by
  induction m generalizing j with
  | zero => simp [Grid.realizes,load]
  | succ m ih =>
    change Grid.realizes I b m (j+1) x (load r F m) ∧ (∀ t ∈ F m, can I b m j x t) ↔ _
    rw [ih _ (by omega)]
    have eq : holds I b n m = can I b m j := by
      unfold holds levelAt
      rw [show n-(m+1)=j by omega]
    constructor
    · rintro ⟨⟨e,h⟩,g⟩
      refine ⟨e,fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k|rfl
      · exact h _ k
      rwa [eq]
    rintro ⟨e,h⟩
    exact ⟨⟨e,fun i hi => h i (by omega)⟩,by rw [← eq]; exact h _ (by omega)⟩

end
end Cyclic
end Covering
