module

public import Covering.CyclicBlocks

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Monoid M] {k n : ℕ}

def label : (n : ℕ) → Req M n → M
  | 0,a => a
  | n+1,a => label n a.2.root

def uniform (m : M) : (n : ℕ) → Req M n → Prop
  | 0,a => m=a
  | n+1,a => everywhere (uniform m n) a.2

def listed (T : List (Row M)) (n : ℕ) (a : Req M n) :=
  ∃ r ∈ T, supports r n a

def sameBase (I : Input A M) (b : Basis) (x y : M) :=
  b = .dd → (I.alph x=∅ ↔ I.alph y=∅)

def atomTest (I : Input A M) (b : Basis) (T : List (Row M)) (n : ℕ) (r : Row M) :=
  ∃ w, (w=[] ∨ ∃ a, w=[a]) ∧ r.m=I.label w ∧
    ∀ k < n, ∀ D ∈ r.L k, (((b = .dd ∨ k+1 < n) ∧ everywhere (uniform r.m k) D) ∨
      (b = .st ∧ n=k+1 ∧ I.alph r.m ⊆ I.alph (label k D.root) ∧
        ∃ g, listed T (k+1) (g,D)))

def bottom (I : Input A M) (b : Basis) (T : List (Row M)) (k : ℕ)
    (r : Row M) (Z : Set (Br M k)) :=
  ∀ D ∈ Z, sameBase I b (label k D.root) r.m ∧ ∃ g, listed T (k+1) (g,D)

def upper (T : List (Row M)) (k l : ℕ) (r : Row M) (Z : Set (Br M k)) :=
  ∀ D ∈ Z, ∀ R, supports r (k+2+l) R →
    ∃ a, joinAt k D l a R ∧ listed T (k+2+l) a

/-- Each ordinary premise belongs to the strict prefix. Only the atom
exception and the middle tests inspect the full list. -/
inductive Derives (P : ∀ i, Set (Br M i) → Prop) (I : Input A M) (b : Basis) (T p : List (Row M)) : ℕ → Row M → Prop
  | atom {n s} : atomTest I b T n s → Derives P I b T p n s
  | weaken {n r s} : r ∈ p → s.m=r.m →
      (agree r s n ∨ ∃ k < n, raiseAt r s k) →
      (∀ i < n, s.L i ⊆ r.L i) → Derives P I b T p n s
  | product {n r q s} : r ∈ p → q ∈ p → agree r s n → agree q s n →
      factor n s r q → Derives P I b T p n s
  | low {k r s Z} : r ∈ p → P k Z → Insertion (k+1) k r s Z →
      bottom I b T k r Z → Derives P I b T p (k+1) s
  | high {k l r s Z} : r ∈ p → P k Z → Insertion (k+2+l) k r s Z →
      upper T k l r Z → Derives P I b T p (k+2+l) s

abbrev Rule (I : Input A M) := Derives (fun _ _ => True) I

def accepted (I : Input A M) (b : Basis) (n : ℕ) (T : List (Row M)) :=
  ∀ p s q, T=p++s::q → Rule I b T p n s

variable [Finite M] [Finite A] (I : Input A M) (b : Basis)
  {x y : Word A} {j : ℕ} {s r : Row M} {T : List (Row M)} {F : Forests M}

theorem real_label (n j) (a) (h : Grid.realizes I b n j x a) : I.μ x=label n a := by
  induction n generalizing j with
  | zero => exact h
  | succ n ih => exact ih (j+1) _ h.1

theorem constant_tree (m : M) (k j)
    (ih : ∀ a, uniform m k a → Grid.realizes I b k (j+1) x a)
    (t) (h : everywhere (uniform m k) t) : can I b k j x t := by
  revert h
  apply Tree.pieces_induction (P := fun u => everywhere (uniform m k) u → can I b k j x u) t
  intro a l _ ind h
  rw [everywhere_node] at h
  exact (can_iff I b _).mpr ⟨x,(positive b A j).compare.refl _,ih a h.1,
    fun u hu => ind _ hu (h.2 _ hu)⟩

theorem constant_real (m : M) (e : I.μ x=m) (n j) (a) (h : uniform m n a) :
    Grid.realizes I b n j x a := by
  induction n generalizing j with
  | zero => exact e.trans h
  | succ n ih =>
    rw [uniform] at h
    rw [Grid.realizes]
    have hnode (t : Tree (Req M n)) :
        ∃ (z : Req M n) (l : List (Tree (Req M n))), t = .node z l := by
      cases t with
      | node z l => exact ⟨z,l,rfl⟩
    obtain ⟨z,l,eq⟩ := hnode a.2
    rw [eq,everywhere_node] at h
    erw [eq]
    exact ⟨ih _ _ h.1,fun t ht => constant_tree I b m n j (ih _) _ (h.2 _ ht)⟩

theorem base_rel (m : sameBase I b (I.μ y) (I.μ x)) : (prior b A 0).rel y x := by
  cases b with
  | st =>
    rintro U (rfl|rfl) h
    · contradiction
    exact mem_univ _
  | dd =>
    have empty (z : Word A) : I.alph (I.μ z)=∅ ↔ z=1 := by
      rw [I.alph_eq]
      exact ⟨Input.alphabet.empty_word z,fun e => e ▸ Input.alphabet.alph_one⟩
    have e := (empty y).symm.trans ((m rfl).trans (empty x))
    rintro U (rfl|rfl|rfl|rfl) h
    · contradiction
    · exact e.mp h
    · exact mt e.mpr h
    exact mem_univ _

def smaller (T : List (Row M)) (n) (s : Row M) (F : Forests M) :=
  ∀ a, listed T n a → rank n a < rank n (load s F n) → ∃ x, Grid.realizes I b n 0 x a

theorem atom_step (law : atomTest I b T n s) (ih : smaller I b T n s F) :
    ∃ x, good I b n s F x := by
  obtain ⟨w,hw,e,test⟩ := law
  have m := (I.on_word w).trans e.symm
  refine ⟨word w,m,?_⟩
  intro k hk D hD d
  rcases test k hk D hD with ⟨_,h⟩|⟨rfl,rfl,alph,g,q⟩
  · exact constant_tree I b s.m _ _ (constant_real I b _ m _ _) D h
  obtain ⟨y,p⟩ := ih _ q (middle_lt d s g)
  change here I .st k 0 y D at p
  have l := real_label I .st _ _ _ p.1
  rw [← l,I.alph_eq,e,I.correct] at alph
  have rel : (positive .st A 0).compare.rel (word w) y := by
    rcases hw with rfl|⟨a,rfl⟩
    · exact st_empty y
    exact (st_letter Input.alphabet a y).mpr (alph List.mem_cons_self)
  unfold holds levelAt
  rw [Nat.sub_self]
  exact (can_iff I .st D).mpr ⟨_,rel,p⟩

variable {Z : Set (Br M k)}

theorem lower_middle (side : bottom I b T k r Z) (ih : smaller I b T (k+1) s F)
    (old : ∃ x, good I b (k+1) r F x) (D) (hD : D ∈ Z) (d : small F k D) :
    ∃ x, middleAt I b k (levelAt (k+1) k) D x ∧ good I b (k+1) r F x := by
  obtain ⟨e,g,q⟩ := side D hD
  obtain ⟨x,hx⟩ := old
  obtain ⟨y,p⟩ := ih _ q (middle_lt d s g)
  change here I b k 0 y D at p
  rw [← real_label I b _ _ _ p.1,← hx.1] at e
  unfold levelAt
  rw [Nat.sub_self]
  exact ⟨x,⟨y,base_rel I b e,p⟩,hx⟩

theorem upper_middle {l} (ins : Insertion (k+2+l) k r s Z)
    (side : upper T k l r Z) (ih : smaller I b T (k+2+l) s F)
    (D) (hD : D ∈ Z) (d : small F k D) :
    ∃ x, middleAt I b k (levelAt (k+2+l) k) D x ∧ good I b (k+2+l) r F x := by
  apply common I b (middle_closed I b _ _ _)
  intro G v sub
  obtain ⟨a,m,q⟩ := side D hD _ ⟨G,v,rfl⟩
  obtain ⟨y,p⟩ := ih a q (joined_lt ins.grades sub d m)
  obtain ⟨x,h,e,t⟩ := restore I b m p
  rw [Nat.zero_add] at h e
  rw [show levelAt (k+2+l) k=l+1 by unfold levelAt; omega]
  exact ⟨x,⟨y,h,e⟩,t⟩

end
end Cyclic
end Covering
