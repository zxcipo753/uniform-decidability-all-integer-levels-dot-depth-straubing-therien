module

public import Covering.Automata

@[expose] public section
open Set
namespace Covering
namespace Free

/-- Finite state machines with executable accepting tests. -/
structure Machine (A : Type) where
  Q : Type
  [states : Fintype Q]
  [eqState : DecidableEq Q]
  start : Q
  step : Q → A → Q
  final : Q → Bool

attribute [instance] Machine.states Machine.eqState

namespace Machine
variable {A : Type} (D E : Machine A)

def dfa : DFA A D.Q := ⟨D.step,D.start,{q | D.final q=true}⟩
def run (w : List A) := w.foldl D.step D.start
def lang := {w | D.final (D.run w) = true}

theorem accepts (w : List A) : w ∈ D.lang ↔ w ∈ D.dfa.accepts := Iff.rfl

theorem snoc (w : List A) (a : A) : D.run (w++[a]) = D.step (D.run w) a := by
  simp [run]

def constant (b : Bool) : Machine A where
  Q := Unit
  start := ()
  step _ _ := ()
  final _ := b

theorem universal : (constant true : Machine A).lang = univ := by ext; simp [lang,constant]
theorem nothing : (constant false : Machine A).lang = ∅ := by ext; simp [lang,constant]

def neg : Machine A := {D with final := fun q => !(D.final q)}

theorem neg_lang : D.neg.lang = D.langᶜ := by
  ext w
  change (!D.final (D.run w)) = true ↔ ¬D.final (D.run w) = true
  simp

def pair (op : Bool → Bool → Bool) : Machine A where
  Q := D.Q × E.Q
  start := (D.start,E.start)
  step p a := (D.step p.1 a,E.step p.2 a)
  final p := op (D.final p.1) (E.final p.2)

theorem pair_run (op : Bool → Bool → Bool) (w : List A) :
    (D.pair E op).run w = (D.run w,E.run w) := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih => rw [snoc,snoc,snoc,ih]; rfl

def join := D.pair E (· || ·)
def meet := D.pair E (· && ·)

theorem join_lang : (D.join E).lang = D.lang ∪ E.lang := by
  ext w
  simp only [join,lang,mem_ofPred_eq,pair_run,mem_union]
  exact Iff.of_eq (Bool.or_eq_true _ _)

theorem meet_lang : (D.meet E).lang = D.lang ∩ E.lang := by
  ext w
  simp only [meet,lang,mem_ofPred_eq,pair_run,mem_inter_iff]
  exact Iff.of_eq (Bool.and_eq_true _ _)

variable [DecidableEq A]
def bridge (i : A) : Machine A where
  Q := D.Q × Finset E.Q
  start := (D.start,∅)
  step p a := (D.step p.1 a, (p.2.image fun q => E.step q a) ∪
    (if a=i ∧ D.final p.1=true then {E.start} else ∅))
  final p := decide (∃ q ∈ p.2, E.final q=true)

theorem bridge_run (i : A) (w : List A) :
    ((D.bridge E i).run w).1 = D.run w ∧
    ∀ q, q ∈ ((D.bridge E i).run w).2 ↔
      ∃ u v, w=u++i::v ∧ u ∈ D.lang ∧ E.run v=q := by
  induction w using List.reverseRecOn with
  | nil => refine ⟨rfl,?_⟩; simp [run,bridge]
  | append_singleton w a ih =>
    rw [snoc,snoc]
    refine ⟨congrArg (fun s => D.step s a) ih.1,?_⟩
    intro q
    let p := (D.bridge E i).run w
    change q ∈ (p.2.image fun s => E.step s a) ∪
      (if a=i ∧ D.final p.1=true then {E.start} else (∅ : Finset E.Q)) ↔ _
    have eq : p.1=D.run w := ih.1
    rw [eq,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (⟨r,hr,rfl⟩|h)
      · obtain ⟨u,v,rfl,hu,rfl⟩ := (ih.2 _).mp hr
        exact ⟨u,v++[a],by simp,hu,snoc _ _ _⟩
      split at h
      · rename_i h'
        obtain ⟨rfl,hf⟩ := h'
        exact ⟨w,[],rfl,hf,(Finset.mem_singleton.mp h).symm⟩
      simp at h
    rintro ⟨u,v,h,hu,rfl⟩
    induction v using List.reverseRecOn with
    | nil =>
      obtain ⟨rfl,ha⟩ := List.append_inj h (by
        have hh := congrArg List.length h
        simp only [List.length_append,List.length_singleton] at hh ⊢
        omega)
      obtain rfl := List.singleton_inj.mp ha
      right
      have he : D.final (D.run w)=true := hu
      rw [ite_eq_left ⟨rfl,he⟩]
      exact Finset.mem_singleton.mpr rfl
    | append_singleton v b _ =>
      rw [← List.cons_append,← List.append_assoc] at h
      obtain ⟨rfl,hb⟩ := List.append_inj h (by
        have hh := congrArg List.length h
        simp only [List.length_append,List.length_singleton] at hh ⊢
        omega)
      obtain rfl := List.singleton_inj.mp hb
      exact Or.inl ⟨_,(ih.2 _).mpr ⟨u,v,rfl,hu,rfl⟩,(snoc _ _ _).symm⟩

theorem bridge_lang (i : A) : (D.bridge E i).lang = marked D.lang i E.lang := by
  ext w
  change decide (∃ q ∈ ((D.bridge E i).run w).2, E.final q=true) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨q,h,hf⟩
    obtain ⟨u,v,e,hu,rfl⟩ := (D.bridge_run E i w).2 _ |>.mp h
    exact ⟨u,v,e,hu,hf⟩
  rintro ⟨u,v,e,hu,hv⟩
  exact ⟨_,((D.bridge_run E i w).2 _).mpr ⟨u,v,e,hu,rfl⟩,hv⟩

end Machine
end Free
end Covering
