module

public import Covering.BoolGap

@[expose] public section
open Set
namespace Covering
namespace Free
variable {A M : Type}

theorem extend [Finite M] (ν : List A → M) (op : M → M → M)
    (app : ∀ x y, ν (x++y)=op (ν x) (ν y)) :
    ∃ μ : Word A → M, (∀ l, μ (word l) = ν l) ∧ (∀ x y, μ (x*y) = op (μ x) (μ y)) ∧
    ∀ m, IsClopen {x | μ x = m} := by
  classical
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin M
  let o : Observer A n := ⟨fun l => e (ν l), fun i j => e (op (e.symm i) (e.symm j)),
    fun u v => by simp [app]⟩
  have key {i j : List A} (h : proj n i=proj n j) : ν i=ν j := by
    have he := (proj_iff n).mp h
    cases n with
    | zero => exact Fin.elim0 (e (ν i))
    | succ n => exact e.injective (congrFun (obs_next.mp he).1 o)
  let f : Factor A n → M := Quotient.lift ν (fun i j h => key ((proj_iff n).mpr h))
  let μ (x : Word A) := f (coord n x)
  refine ⟨μ,fun _ => rfl,?_,fun m =>
    (isClopen_discrete {i | f i=m}).preimage (cont n)⟩
  intro x y
  obtain ⟨u,hu⟩ := approx x n
  obtain ⟨v,hv⟩ := approx y n
  change f (coord n x * coord n y)=op (f (coord n x)) (f (coord n y))
  rw [hu,hv]
  exact app u v

structure Alphabet (A : Type) where
  alph : Word A → Set A
  finite : ∀ l, alph (word l)={a | a ∈ l}
  mul : ∀ x y, alph (x*y)=alph x ∪ alph y
  fiber : ∀ U, IsClopen {x | alph x=U}

theorem alphabet_exists [Finite A] : Nonempty (Alphabet A) := by
  obtain ⟨f,hf,hm,hc⟩ := extend (fun l : List A => {a | a ∈ l}) (· ∪ ·)
    (fun i j => by ext; simp)
  exact ⟨⟨f,hf,hm,hc⟩⟩

namespace Alphabet
variable (a : Alphabet A)

def AT : Tests (Word A) where
  sets := {U | IsClopen U ∧ ∀ x y, a.alph x=a.alph y → x ∈ U → y ∈ U}
  clopen _ h := h.1

def P₁ := pol a.AT
def P₂ := pol (bool a.P₁)

theorem class_mem (x : Word A) : {z | a.alph z=a.alph x} ∈ a.AT.sets :=
  ⟨a.fiber _,fun _ _ h k => h.symm.trans k⟩

theorem zeroth (x y : Word A) : a.AT.compare.rel x y ↔ a.alph x=a.alph y :=
  ⟨fun h => (show a.alph y=a.alph x from h _ (a.class_mem x) rfl).symm,
    fun e _ h => h.2 x y e⟩

theorem alph_one : a.alph 1=∅ := by
  change a.alph (word [])=∅
  rw [a.finite]
  simp

theorem empty_word (x : Word A) (h : a.alph x=∅) : x=1 := by
  by_contra he
  obtain ⟨l,hl,ne⟩ := dense.exists_mem_open
    ((a.fiber ∅).isOpen.inter (isClosed_singleton (x := (1 : Word A))).isOpen_compl)
    ⟨x,h,he⟩
  change a.alph (word l)=∅ at hl
  rw [a.finite] at hl
  cases l with
  | nil => exact ne rfl
  | cons i l => exact (show i ∈ (∅ : Set A) by rw [← hl]; exact List.mem_cons_self).elim

theorem unit_test : {(1 : Word A)} ∈ a.AT.sets := by
  · have eq : {(1 : Word A)}={x | a.alph x=a.alph 1} := by
      ext x
      exact ⟨fun e => congrArg a.alph e,fun h => a.empty_word x (Eq.trans h a.alph_one)⟩
    rw [eq]
    exact a.class_mem 1

theorem gap : Gap a.AT := by
  refine ⟨⟨isClopen_univ,fun _ _ _ _ => mem_univ _⟩,?_,?_⟩
  · exact fun hu hv => ⟨hu.1.inter hv.1,fun x y e k =>
      ⟨hu.2 x y e k.1,hv.2 x y e k.2⟩⟩
  intro U x y hu h
  refine ⟨_,a.class_mem x,_,a.class_mem y,rfl,rfl,?_⟩
  rintro _ ⟨u,hu',v,hv',rfl⟩
  exact hu.2 (x*y) (u*v) (by rw [a.mul,a.mul,show a.alph u=a.alph x from hu',show a.alph v=a.alph y from hv']) h

theorem alph_low {x y : Word A} (h : a.P₁.compare.rel x y) : a.alph x=a.alph y :=
  (a.zeroth x y).mp fun _ hu => h _ (pol_gap_mem hu)

variable [Finite A]

theorem comparison₁ : ProductLaws a.P₁.compare := pol_laws a.gap

theorem comparison₂ : ProductLaws a.P₂.compare := pol_laws (bool_gap (pol_gap a.gap))

theorem simple₁ (x : Word A) (hx : atom (words A) x)
    (y : Word A) (h : a.P₁.compare.rel x y) : y=x := pol_simple a.unit_test x hx y h

theorem simple₂ (x : Word A) (hx : atom (words A) x)
    (y : Word A) (h : a.P₂.compare.rel x y) : y=x :=
  a.simple₁ x hx y (refine_bool h).1

end Alphabet
end Free
end Covering
