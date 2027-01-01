module

public import Covering.CoverSearch

@[expose] public section
open Set
namespace Covering
namespace Free

namespace Input
variable {M A J : Type} [Fintype A] [DecidableEq A] [Monoid M] [Fintype M] [DecidableEq M]
    [Fintype J] [DecidableEq J] (I : Input A M) (acc : Option J → M → Bool)

omit [DecidableEq A] in
theorem reduce_cover (point : Finset M → Bool)
    (hp : ∀ s, s.Nonempty → (point s=true ↔ Pointlike alphabet.P₂.compare I.μ (s : Set M))) :
    Tests.coverCheck acc point=true ↔ coversWords (straubing A 3)
      {w | acc none (I.label w)=true} (fun j => {w | acc (some j) (I.label w)=true}) := by
  have e (i) : trace (I.μ ⁻¹' {m | acc i m=true})={w | acc i (I.label w)=true} := by
    ext w
    simp [trace,I.on_word]
  have h := Tests.coverCheck_spec alphabet.P₂ word dense I.μ acc point
    (fun _ => I.clopen_recognized _) hp
  rw [covers_trace,← alphabet.level_three,finite_levels] at h
  simp only [e] at h
  exact h

variable (letters : List A) (yes : Finset M → ℕ → Bool)

def terminate (U : Finset M) :=
  ∃ n, yes U n=true ∨ I.refuteStage letters U n=true

def pointSearch (total : ∀ U, U.Nonempty → I.terminate letters yes U)
    (U : Finset M) : Bool :=
  if h : U.Nonempty then search (yes U) (I.refuteStage letters U) (total U h) else false

theorem combine_searches (all : ∀ a, a ∈ letters)
    (pos : ∀ U : Finset M, U.Nonempty → ((∃ n, yes U n=true) ↔
      hasCertificate (insert 1 (range fun i => I.label [i])) I.alph (U : Set M))) :
    ∃ total, Tests.coverCheck acc (I.pointSearch letters yes total)=true ↔
      coversWords (straubing A 3) {w | acc none (I.label w)=true}
        (fun j => {w | acc (some j) (I.label w)=true}) := by
  have stop (U : Finset M) (h : U.Nonempty) := I.point_search letters U all h (yes U) (pos U h)
  choose total ht using stop
  refine ⟨total,I.reduce_cover acc _ ?_⟩
  intro s hs
  simp only [pointSearch,hs,dite_true]
  exact ht s hs

end Input

namespace Machine
variable {A J : Type} [DecidableEq A] [Fintype A] [DecidableEq J] [Fintype J]
variable (D : Option J → Machine A)

/-- All simultaneous actions, including unreachable ones. -/
structure Label (D : Option J → Machine A) where
  action : ∀ i, (D i).Q → (D i).Q
  seen : Finset A

omit [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] in
theorem label_ext {x y : Label D} (he : ∀ i q, x.action i q=y.action i q) (hs : x.seen=y.seen) :
    x=y := by
  cases x
  cases y
  exact congrArg₂ Label.mk (funext fun i => funext (he i)) hs

def fields : Label D ≃ ((∀ i, (D i).Q → (D i).Q) × Finset A) where
  toFun x := (x.action,x.seen)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Label D) := Fintype.ofEquiv _ (fields D).symm
instance : DecidableEq (Label D) := (fields D).injective.decidableEq

instance : Monoid (Label D) where
  one := ⟨fun _ q => q,∅⟩
  mul x y := ⟨fun i q => y.action i (x.action i q),x.seen ∪ y.seen⟩
  one_mul _ := label_ext _ (fun _ _ => rfl) (Finset.empty_union _)
  mul_one _ := label_ext _ (fun _ _ => rfl) (Finset.union_empty _)
  mul_assoc _ _ _ := label_ext _ (fun _ _ => rfl) (Finset.union_assoc _ _ _)

def simultaneous : Input A (Label D) where
  label w := ⟨fun i q => (D i).dfa.evalFrom q w,w.toFinset⟩
  nil := label_ext _ (fun _ _ => rfl) rfl
  app u v := label_ext _ (fun _ _ => DFA.evalFrom_of_append _ _ _ _) (List.toFinset_append)
  alph m := ↑m.seen
  correct _ := by ext; simp

def finalLabel (i : Option J) (m : Label D) : Bool :=
  (D i).final (m.action i (D i).start)

def dfaSearch (letters : List A) (yes : Finset (Label D) → ℕ → Bool)
    (total : ∀ U, U.Nonempty → (simultaneous D).terminate letters yes U) :=
  Tests.coverCheck (finalLabel D) ((simultaneous D).pointSearch letters yes total)

theorem dfa_search_spec (letters : List A) (all : ∀ a, a ∈ letters)
    (yes : Finset (Label D) → ℕ → Bool)
    (pos : ∀ U : Finset (Label D), U.Nonempty → ((∃ n, yes U n=true) ↔
      hasCertificate (insert 1 (range fun i => (simultaneous D).label [i]))
        (simultaneous D).alph (U : Set (Label D)))) :
    ∃ total, dfaSearch D letters yes total=true ↔
      coversWords (straubing A 3) (D none).lang (fun j => (D (some j)).lang) :=
  (simultaneous D).combine_searches (finalLabel D) letters yes all pos

end Machine
end Free
end Covering
