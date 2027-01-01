module

public import Covering.FiniteWords
public import Mathlib.Computability.DFA

@[expose] public section
open Set
namespace Covering
namespace Free

namespace Input
variable {A M : Type} [Monoid M] [Finite M] [Finite A] (I : Input A M)

theorem short_labels : I.model.atoms = insert 1 (range fun i => I.label [i]) := by
  ext m
  constructor
  · rintro ⟨_,⟨l,rfl,h⟩,rfl⟩
    change I.μ (word l) ∈ _
    rw [I.on_word]
    match l with
    | [] => exact Or.inl I.nil
    | [x] => exact Or.inr ⟨x,rfl⟩
    | x::y::u => simp at h
  rintro (rfl|⟨x,rfl⟩)
  · exact ⟨_,⟨[],rfl,by simp⟩,I.model.unit⟩
  exact ⟨_,⟨[x],rfl,by simp⟩,I.on_word _⟩

theorem finite_cover {J : Type} (acc : Option J → Set M) :
    coversWords (straubing A 3) (I.label ⁻¹' acc none) (fun j => I.label ⁻¹' acc (some j)) ↔
    ¬∃ f : Option J → M, (∀ i, f i ∈ acc i) ∧
      hasCertificate (insert 1 (range fun i => I.label [i])) I.alph (range f) := by
  have e (i) : trace (I.μ ⁻¹' acc i) = I.label ⁻¹' acc i := by
    ext w
    simp only [trace,mem_preimage,on_word]
  have h := I.cover_iff acc
  rw [covers_trace,← alphabet.level_three,finite_levels,I.short_labels,e] at h
  simp only [e] at h
  exact h

end Input

namespace Automata
variable {A J : Type} {Q : Option J → Type}

structure Action (A : Type) (Q : Option J → Type) where
  act : ∀ i, Q i → Q i
  seen : Set A

theorem action_ext {f g : Action A Q} (a : ∀ i q, f.act i q=g.act i q) (b : f.seen=g.seen) :
    f=g := by
  cases f
  cases g
  exact congrArg₂ Action.mk (funext fun i => funext (a i)) b

instance : Monoid (Action A Q) where
  mul f g := ⟨fun i q => g.act i (f.act i q),f.seen ∪ g.seen⟩
  one := ⟨fun _ q => q,∅⟩
  one_mul f := action_ext (fun _ _ => rfl) (empty_union _)
  mul_one f := action_ext (fun _ _ => rfl) (union_empty _)
  mul_assoc f g h := action_ext (fun _ _ => rfl) (union_assoc _ _ _)

instance [Finite J] [Finite A] [∀ i, Finite (Q i)] : Finite (Action A Q) :=
  Finite.of_injective (fun f => (f.act,f.seen)) (by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    simpa using h)

variable (D : ∀ i, DFA A (Q i))

def transition (w : List A) : Action A Q :=
  ⟨fun i q => (D i).evalFrom q w,{a | a ∈ w}⟩

theorem transition_mul (u v : List A) :
    transition D (u++v) = transition D u * transition D v := by
  refine action_ext (fun i q => DFA.evalFrom_of_append _ _ _ _) ?_
  change {a | a ∈ u++v} = {a | a ∈ u} ∪ {a | a ∈ v}
  ext; simp

def generated : Submonoid (Action A Q) where
  carrier := range (transition D)
  one_mem' := ⟨[],by
    refine action_ext (fun _ _ => rfl) ?_
    change {a : A | a ∈ ([] : List A)}=∅
    ext; simp⟩
  mul_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u++v,transition_mul D u v⟩

def input : Input A (generated D) where
  label l := ⟨transition D l,l,rfl⟩
  nil := Subtype.ext (by
    change transition D [] = 1
    refine action_ext (fun _ _ => rfl) ?_
    change {a : A | a ∈ ([] : List A)}=∅
    ext; simp)
  app _ _ := Subtype.ext (transition_mul _ _ _)
  alph m := m.val.seen
  correct _ := rfl

theorem onto : Function.Surjective (input D).label := by
  rintro ⟨_,w,rfl⟩
  exact ⟨w,rfl⟩

def accepting (i : Option J) : Set (generated D) :=
  {s | s.val.act i (D i).start ∈ (D i).accept}

theorem recognizes (i : Option J) (w : List A) :
    (input D).label w ∈ accepting D i ↔ w ∈ (D i).accepts := Iff.rfl

variable [Finite A] [Finite J] [∀ i, Finite (Q i)]

theorem st3_cover :
    coversWords (straubing A 3) {w | w ∈ (D none).accepts}
      (fun j => {w | w ∈ (D (some j)).accepts}) ↔
    ¬∃ f : Option J → generated D, (∀ i, f i ∈ accepting D i) ∧
      hasCertificate (insert 1 (range fun i => (input D).label [i])) (input D).alph (range f) :=
  (input D).finite_cover (accepting D)

end Automata
end Free
end Covering
