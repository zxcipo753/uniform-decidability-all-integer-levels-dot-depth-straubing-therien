module

public import Covering.CyclicFactors

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) {n k j : ℕ} {w c : Sizes}
  {x y : Word A} {T : List (Row M)}

def includesGrid (w c : Sizes) (n : ℕ) (T : List (Row M)) :=
  ∀ x a, (eval I b w c n 0).holds x a → row w c n a ∈ T

theorem list_support (inc : includesGrid I b w c n T)
    {a} (h : supported I b w c n 0 x a) : listed T n a := by
  obtain ⟨d,e,k⟩ := h
  exact ⟨_,inc x d e,(read_iff n d _).mpr k⟩

theorem true_can (ok : sufficient M w c n) (a : C M w c n)
    (h : (eval I b w c n 0).holds x a) (hk : k < n) (D) (m : D ∈ (row w c n a).L k) :
    holds I b n k x D := by
  let F : Forests M := Function.update (fun _ => []) k [D]
  have top : F k=[D] := Function.update_self ..
  have v : valid (row w c n a) F n := by
    intro i _ t ht
    by_cases e : i=k
    · subst i; rw [top] at ht; rwa [List.mem_singleton.mp ht]
    simp [F,e] at ht
  have sup := (read_iff n a _).mp ⟨F,v,rfl⟩
  have z := true_realization I b n 0 w c ok x _ ⟨a,h,sup⟩
  exact ((load_iff I b _ _ _ _ rfl).mp z).2 k hk D (by rw [top]; exact List.mem_cons_self)

theorem rigid_tree (atom : Covering.atom (words A) x) (ok : b = .dd ∨ 0 < j)
    (ih : ∀ a, Grid.realizes I b k (j+1) x a → uniform (I.μ x) k a)
    (t) (h : can I b k j x t) : everywhere (uniform (I.μ x) k) t := by
  revert h
  apply Tree.pieces_induction (P := fun u => can I b k j x u →
    everywhere (uniform (I.μ x) k) u) t
  intro a l _ ind h
  obtain ⟨y,e,m,g⟩ := (can_iff I b _).mp h
  obtain rfl := simple_all b j ok _ atom _ e
  rw [everywhere_node]
  exact ⟨ih a m,fun u hu => ind u hu (g _ hu)⟩

theorem rigid_real (atom : Covering.atom (words A) x) (n j) (ok : b = .dd ∨ 0 < j)
    (a) (h : Grid.realizes I b n j x a) : uniform (I.μ x) n a := by
  induction n generalizing j with
  | zero => exact h
  | succ n ih =>
    rw [Grid.realizes] at h
    rw [uniform]
    have hnode (t : Tree (Req M n)) :
        ∃ (v : Req M n) (l : List (Tree (Req M n))), t = .node v l := by
      cases t with
      | node v l => exact ⟨v,l,rfl⟩
    obtain ⟨v,l,e⟩ := hnode a.2
    erw [e] at h
    rw [e,everywhere_node]
    have prev := ih (j+1) (Or.inr (by omega))
    exact ⟨prev v h.1,fun t ht => rigid_tree I b atom ok prev _ (h.2 t ht)⟩

theorem middle_word (ok : sufficient M w c (k+1)) (d : Br M k) (h : branch I b w c k j x d) :
    ∃ y, (positive b A j).compare.rel x y ∧ I.μ y=label k d.root ∧
      supported I b w c (k+1) j y (c k,d) := by
  obtain ⟨y,m,s⟩ := middle I b k j w c ok x d h
  have e := true_realization I b (k+1) j w c ok y (c k,d) s
  exact ⟨y,m,real_label I b k (j+1) d.root e.1,s⟩

theorem atom_rule (inc : includesGrid I b w c n T) (ok : sufficient M w c n)
    (a : C M w c n) (h : (eval I b w c n 0).holds x a) (atom : Covering.atom (words A) x) :
    atomTest I b T n (row w c n a) := by
  have labelEq := (true_label I b w c n 0 x a h).trans (row_m a).symm
  obtain ⟨u,e,size⟩ := atom
  change word u=x at e
  subst x
  have shape : u=[] ∨ ∃ i, u=[i] := by
    cases u with
    | nil => exact .inl rfl
    | cons i l =>
      simp only [List.length_cons] at size
      exact .inr ⟨i,by rw [List.eq_nil_of_length_eq_zero (show l.length=0 by omega)]⟩
  refine ⟨u,shape,labelEq.symm.trans (I.on_word _),?_⟩
  intro k hk D m
  by_cases test : b = .dd ∨ k+1 < n
  · have t : b = .dd ∨ 0 < levelAt n k := test.imp_right (by unfold levelAt; omega)
    have atom : Covering.atom (words A) (word u) := ⟨u,rfl,size⟩
    refine .inl ⟨test,?_⟩
    rw [← labelEq]
    exact rigid_tree I b atom t (rigid_real I b atom k _ (.inr (by omega))) D
      (true_can I b ok a h hk D m)
  push Not at test
  obtain rfl : n=k+1 := by omega
  obtain rfl : b = .st := by cases b <;> simp_all
  rw [row_l] at m
  have sub := ((eval I .st w c k 1).project_step _ (all_laws .st 0)
    a.tag.1 a.tag.2 _ _ _ h).2
  obtain ⟨y,rel,lab,sup⟩ := middle_word I .st (j := 0) ok D (allowed_mono sub m)
  refine .inr ⟨rfl,rfl,?_,c k,list_support I .st inc sup⟩
  rw [← labelEq,I.on_word,I.correct,← lab,I.alph_eq]
  rcases shape with rfl|⟨i,rfl⟩
  · simp
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact (st_letter Input.alphabet z y).mp rel

theorem bottom_test (inc : includesGrid I b w c (k+1) T)
    (ok : sufficient M w c (k+1)) (r : Row M) (e : I.μ x=r.m) :
    bottom I b T k r {D | branch I b w c k 0 x D} := by
  intro D hD
  obtain ⟨y,rel,lab,sup⟩ := middle_word I b (j := 0) ok D hD
  refine ⟨?_,c k,list_support I b inc sup⟩
  intro hb
  subst b
  rw [← lab,← e,I.alph_eq,I.alph_eq]
  have empty (z : Word A) : Input.alphabet.alph z=∅ ↔ z=1 :=
    ⟨Input.alphabet.empty_word z,fun t => t ▸ Input.alphabet.alph_one⟩
  rw [empty,empty]
  exact ⟨fun h => unit_minimal .dd 0 _ (h ▸ rel),
    fun h => rel {1} (pol_gap_mem (Or.inr (Or.inl rfl))) h⟩

end
end Cyclic
end Covering
