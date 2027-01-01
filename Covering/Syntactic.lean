module

public import Covering.Reduction

@[expose] public section
open Set
namespace Covering
namespace Free
namespace Machine
variable {A : Type} (D : Machine A)

abbrev Transform := D.Q → D.Q

def allStarts : Machine A where
  Q := D.Transform
  start := id
  step f a := fun q => D.step (f q) a
  final _ := false

def trans (w : List A) : D.Transform := D.allStarts.run w

theorem trans_eq (w : List A) (q) : D.trans w q = D.dfa.evalFrom q w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    unfold trans at *
    rw [snoc,DFA.evalFrom_append_singleton,← ih]
    rfl

theorem trans_mul (u v : List A) : D.trans (u++v)= D.trans v ∘ D.trans u := by
  ext q
  simp only [Function.comp_apply,trans_eq,DFA.evalFrom_of_append]

variable [Fintype A]

def transformations : Finset D.Transform := D.allStarts.reach (Fintype.card D.allStarts.Q)

theorem occurs (w) : D.trans w ∈ D.transformations := D.allStarts.reach_complete w

theorem attained {f} (h : f ∈ D.transformations) : ∃ w, D.trans w=f :=
  D.allStarts.reach_sound _ h

abbrev Matrix := D.Transform → D.Transform → Bool

def observe (f : D.Transform) : D.Matrix :=
  fun u v => decide (u ∈ D.transformations ∧ v ∈ D.transformations) &&
    D.final (v (f (u D.start)))

theorem contexts (w u v : List A) :
    D.observe (D.trans w) (D.trans u) (D.trans v) = true ↔ u++w++v ∈ D.lang := by
  change _ ↔ D.final (D.dfa.evalFrom D.start (u++w++v))=true
  rw [← trans_eq]
  simp [observe,D.occurs,D.trans_mul]

theorem syntactic_iff (w z : List A) :
    D.observe (D.trans w) = D.observe (D.trans z) ↔
    ∀ u v, u++w++v ∈ D.lang ↔ u++z++v ∈ D.lang := by
  constructor
  · intro h u v
    rw [← D.contexts,← D.contexts,h]
  intro h
  funext f g
  by_cases he : f ∈ D.transformations ∧ g ∈ D.transformations
  · obtain ⟨u,rfl⟩ := D.attained he.1
    obtain ⟨v,rfl⟩ := D.attained he.2
    exact Bool.eq_iff_iff.mpr ((D.contexts _ _ _).trans ((h u v).trans (D.contexts _ _ _).symm))
  simp [observe,he]

theorem context_mul {w z s t}
    (a : D.observe (D.trans w) = D.observe (D.trans z))
    (b : D.observe (D.trans s) = D.observe (D.trans t)) :
    D.observe (D.trans (w++s)) = D.observe (D.trans (z++t)) := by
  apply (D.syntactic_iff _ _).mpr
  intro u v
  have h := (D.syntactic_iff _ _).mp a u (s++v)
  have k := (D.syntactic_iff _ _).mp b (u++z) v
  simp only [List.append_assoc] at h k ⊢
  exact h.trans k

def classes := D.transformations.image D.observe
abbrev Syntactic := ↥D.classes

def morphism (w : List A) : D.Syntactic :=
  ⟨_,Finset.mem_image.mpr ⟨_,D.occurs w,rfl⟩⟩

theorem morphism_onto : Function.Surjective D.morphism := by
  intro x
  obtain ⟨f,hf,e⟩ := Finset.mem_image.mp x.property
  obtain ⟨w,rfl⟩ := D.attained hf
  exact ⟨w,Subtype.ext e⟩

theorem morphism_eq (w z) : D.morphism w=D.morphism z ↔
    ∀ u v, u++w++v ∈ D.lang ↔ u++z++v ∈ D.lang :=
  Subtype.ext_iff.trans (D.syntactic_iff w z)

/-- Relational multiplication avoids choosing representatives of classes. -/
def compose (x y : D.Syntactic) : D.Matrix :=
  fun u v => decide (∃ f ∈ D.transformations, ∃ g ∈ D.transformations,
    D.observe f=x.val ∧ D.observe g=y.val ∧ D.observe (g ∘ f) u v=true)

theorem compose_eval (w z) :
    D.compose (D.morphism w) (D.morphism z) = (D.morphism (w++z)).val := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  rw [compose,decide_eq_true_eq]
  constructor
  · rintro ⟨f,hf,g,hg,ef,eg,e⟩
    obtain ⟨p,rfl⟩ := D.attained hf
    obtain ⟨q,rfl⟩ := D.attained hg
    rw [← D.trans_mul,D.context_mul (z := w) (t := z) ef eg] at e
    exact e
  intro h
  exact ⟨_,D.occurs w,_,D.occurs z,rfl,rfl,by rw [← D.trans_mul]; exact h⟩

def composeClass (x y : D.Syntactic) : D.Syntactic :=
  ⟨D.compose x y,by
    obtain ⟨p,rfl⟩ := D.morphism_onto x
    obtain ⟨q,rfl⟩ := D.morphism_onto y
    rw [compose_eval]
    exact Subtype.property _⟩

theorem compose_class (w z) :
    D.composeClass (D.morphism w) (D.morphism z) = D.morphism (w++z) :=
  Subtype.ext (D.compose_eval _ _)

instance syntacticMonoid : Monoid D.Syntactic where
  one := D.morphism []
  mul := D.composeClass
  one_mul x := by
    obtain ⟨w,rfl⟩ := D.morphism_onto x
    exact D.compose_class [] w
  mul_one x := by
    obtain ⟨w,rfl⟩ := D.morphism_onto x
    exact (D.compose_class w []).trans (by rw [List.append_nil])
  mul_assoc x y z := by
    obtain ⟨u,rfl⟩ := D.morphism_onto x
    obtain ⟨v,rfl⟩ := D.morphism_onto y
    obtain ⟨w,rfl⟩ := D.morphism_onto z
    change D.composeClass (D.composeClass _ _) _ = D.composeClass _ (D.composeClass _ _)
    rw [compose_class,compose_class,compose_class,compose_class,List.append_assoc]

theorem morphism_mul (w z) : D.morphism (w++z)=D.morphism w*D.morphism z :=
  (D.compose_class _ _).symm

def fiberMachine (m : D.Syntactic) : Machine A where
  Q := D.Syntactic
  start := 1
  step q i := q * D.morphism [i]
  final q := decide (q=m)

theorem fiber_run (m : D.Syntactic) (w) : (D.fiberMachine m).run w=D.morphism w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih => rw [snoc,ih,morphism_mul]; rfl

theorem fiber_language (m : D.Syntactic) :
    (D.fiberMachine m).lang = {w | D.morphism w=m} := by
  ext w
  change (D.fiberMachine m).final ((D.fiberMachine m).run w)=true ↔ D.morphism w=m
  rw [D.fiber_run]
  exact decide_eq_true_iff

end Machine
end Free
end Covering
