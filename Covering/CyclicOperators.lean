module

public import Covering.CyclicInspect

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000


def inspect (s : Plan M K n) (P : Effects (View M K n) → Prop) [DecidablePred P]
    (Q : Br M n → Prop)
    (law : ∀ t v, (request M K n).trees.Accurate (obs K) t v → (P v ↔ Q t)) :
    Decidable (∀ t ∈ Lang s, Q t) :=
  decidable_of_iff _ (allOn_iff s P Q law)

def subD (s p : Plan M K n) : Decidable (Lang s ⊆ Lang p) :=
  decidable_of_iff _ ((layer M K n).incl_spec K s p)

def mulD (s p q : Plan M K n) :
    Decidable (∀ t ∈ Lang s, ∃ u ∈ Lang p, ∃ v ∈ Lang q, mult n t u v) := by
  refine inspect s (fun v => ∃ z ∈ v.2.1, reads p z.1 ∧ reads q z.2) _ ?_
  intro t v h
  constructor
  · rintro ⟨⟨x,y⟩,m,a,b⟩
    obtain ⟨u,w,k,rfl,rfl⟩ := (h.2.1 _ _).mp m
    exact ⟨_,(reads_obs _ _).mp a,_,(reads_obs _ _).mp b,k⟩
  rintro ⟨u,a,w,b,m⟩
  exact ⟨(_,_),(h.2.1 _ _).mpr ⟨u,w,m,rfl,rfl⟩,(reads_obs _ _).mpr a,(reads_obs _ _).mpr b⟩

def tripleD (s p q : Plan M K n) :
    Decidable (∀ t ∈ Lang s, ∃ D ∈ Lang q, ∃ a ∈ Lang p, ∃ c ∈ Lang p,
      ∃ u, mult n t u c ∧ mult n u a D) := by
  refine inspect s (fun v => ∃ z ∈ v.2.2.1, reads p z.1 ∧ reads q z.2.1 ∧ reads p z.2.2) _ ?_
  intro t v h
  constructor
  · rintro ⟨⟨x,y,z⟩,m,a,b,c⟩
    obtain ⟨u,w,r,k,rfl,rfl,rfl⟩ := (h.2.2.1 _ _ _).mp m
    exact ⟨_,(reads_obs _ _).mp b,_,(reads_obs _ _).mp a,_,(reads_obs _ _).mp c,k⟩
  rintro ⟨w,b,u,a,r,c,m⟩
  exact ⟨(_,_,_),(h.2.2.1 _ _ _).mpr ⟨u,w,r,m,rfl,rfl,rfl⟩,(reads_obs _ _).mpr a,
    (reads_obs _ _).mpr b,(reads_obs _ _).mpr c⟩

def syncD (s p : Plan M K n) :
    Decidable (∀ t ∈ Lang s, ∃ u ∈ Lang p, Sync (change n) u t) := by
  refine inspect s (fun v => ∃ z ∈ v.2.2.2, reads p z) _ ?_
  intro t v h
  constructor
  · rintro ⟨x,m,a⟩
    obtain ⟨u,k,rfl⟩ := (h.2.2.2 _).mp m
    exact ⟨_,(reads_obs _ _).mp a,((altered _ _).mp k).1⟩
  rintro ⟨u,a,m⟩
  exact ⟨_,(h.2.2.2 _).mpr
    ⟨u,(altered _ _).mpr ⟨m,by_letter within_letters _ _ a⟩,rfl⟩,(reads_obs _ _).mpr a⟩

end Recognizer
end Cyclic
end Covering
