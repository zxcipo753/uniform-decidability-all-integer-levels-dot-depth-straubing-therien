module

public import Covering.Input

@[expose] public section
open Set
namespace Covering
namespace Free
variable {A : Type} [Finite A] {B : Tests (Word A)} {U V : Lang A}

omit [Finite A] in
theorem clopen_ext (hu : IsClopen U) (hv : IsClopen V)
    (h : ∀ w, word w ∈ U ↔ word w ∈ V) : U=V := by
  have aux {X Y : Lang A} (a : IsClopen X) (b : IsClopen Y)
      (f : ∀ w, word w ∈ X → word w ∈ Y) : X ⊆ Y := by
    intro x hx
    by_contra hn
    obtain ⟨w,hw,he⟩ := dense.exists_mem_open (a.isOpen.inter b.isClosed.isOpen_compl)
      ⟨x,hx,hn⟩
    exact he (f w hw)
  exact Subset.antisymm (aux hu hv fun _ => (h _).mp) (aux hv hu fun _ => (h _).mpr)

theorem finite_mark (a : A) (w : List A) :
    word w ∈ mark U a V ↔ ∃ i j, w=i++a::j ∧ word i ∈ U ∧ word j ∈ V := by
  constructor
  · rintro ⟨x,hx,y,hy,e⟩
    obtain ⟨k,j,rfl,hk,hj⟩ := (words A).finite_cut e
    obtain ⟨i,l,rfl,hi,hl⟩ := (words A).finite_cut hk.symm
    have e' : l=[a] := injective hl
    subst l
    exact ⟨i,j,List.append_assoc i [a] j,by rwa [show word i=x from hi],
      by rwa [show word j=y from hj]⟩
  rintro ⟨i,j,rfl,hi,hj⟩
  exact ⟨_,hi,_,hj,by rw [show i++a::j = (i++[a])++j by simp,word_append,word_append]⟩

omit [Finite A] in
theorem pol_union (hu : U ∈ (pol B).sets) (hv : V ∈ (pol B).sets) :
    U ∪ V ∈ (pol B).sets := by
  refine ⟨hu.1.union hv.1,?_⟩
  rintro x (hx|hx)
  · obtain ⟨P,hp,h,hs⟩ := hu.2 x hx
    exact ⟨_,hp,h,hs.trans subset_union_left⟩
  obtain ⟨P,hp,h,hs⟩ := hv.2 x hx
  exact ⟨_,hp,h,hs.trans subset_union_right⟩

omit [Finite A] in
theorem pol_empty (B : Tests (Word A)) : ∅ ∈ (pol B).sets := ⟨isClopen_empty,by simp⟩

theorem pol_extend {D : Tests (Word A)} (inc : ∀ L ∈ B.sets, L ∈ (pol D).sets) (hu : U ∈ (pol B).sets) :
    U ∈ (pol D).sets := by
  refine ⟨hu.1,?_⟩
  intro x hx
  obtain ⟨L,hl,hm,hs⟩ := hu.2 _ hx
  have step (V) (hv : Monomial B V) : V ∈ (pol D).sets := by
    induction hv with
    | gap h => exact inc _ h
    | step a h _ ih => exact pol_mark a (inc _ h) ih
  obtain ⟨P,hp,h,s⟩ := (step _ hl).2 _ hm
  exact ⟨P,hp,h,s.trans hs⟩

def ST (A : Type) : Tests (Word A) where
  sets := {U | U=∅ ∨ U=univ}
  clopen := by
    rintro _ (rfl|rfl)
    · exact isClopen_empty
    exact isClopen_univ

def level (A : Type) : ℕ → Tests (Word A)
  | 0 => ST A
  | n+1 => bool (pol (level A n))

def subseqLang : List A → Lang A
  | [] => univ
  | a::l => mark univ a (subseqLang l)

theorem subseq_mem (l : List A) : subseqLang l ∈ (pol (ST A)).sets := by
  induction l with
  | nil => exact pol_gap_mem (Or.inr rfl)
  | cons a _ ih => exact pol_mark a (pol_gap_mem (Or.inr rfl)) ih

omit [Finite A] in
theorem decompose_ST {U : Lang A} (h : Monomial (ST A) U) :
    U=∅ ∨ ∃ l, U=subseqLang l := by
  induction h with
  | gap h =>
    rcases h with h|rfl
    · exact Or.inl h
    exact Or.inr ⟨[],rfl⟩
  | step a h _ ih =>
    rcases h with rfl|rfl
    · exact Or.inl (by ext; simp [mark])
    rcases ih with rfl|⟨l,rfl⟩
    · exact Or.inl (by ext; simp [mark])
    exact Or.inr ⟨a::l,rfl⟩

theorem finite_subseq (l w : List A) : word w ∈ subseqLang l ↔ l.Sublist w := by
  induction l generalizing w with
  | nil => simp [subseqLang]
  | cons a l ih =>
    rw [subseqLang,finite_mark]
    constructor
    · rintro ⟨i,j,rfl,_,h⟩
      exact ((ih j).mp h).cons_cons a |>.trans (List.sublist_append_right _ _)
    intro h
    have aux {v u : List A} (k : u.Sublist v) :
        ∀ i t, u=i::t → ∃ p q, v=p++i::q ∧ t.Sublist q := by
      induction k with
      | slnil => simp
      | cons b _ hi =>
        intro i t e
        obtain ⟨p,q,rfl,k⟩ := hi i t e
        exact ⟨b::p,q,rfl,k⟩
      | cons_cons b k _ =>
        intro i t e
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact ⟨[],_,rfl,k⟩
    obtain ⟨p,q,e,s⟩ := aux h a l rfl
    exact ⟨p,q,e,mem_univ _,(ih q).mpr s⟩

end Free
end Covering
