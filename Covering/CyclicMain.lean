module

public import Covering.CyclicDecision

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
set_option synthInstance.maxSize 32768


namespace Automata

variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J]
  (b : Basis) (n : ℕ) (D : Machine A) (E : J → Machine A)

/-- A single covering procedure for both bases and all integer levels. -/
def cover : Bool :=
  match n with
  | 0 => Machine.baseDecision b D E
  | l+1 => @decide _ (positiveD b l (fun i : Option J => i.elim D E))

theorem cover_correct :
    cover b n D E=true ↔ coversWords (hierarchy b A n) D.lang (fun j => (E j).lang) := by
  cases n with
  | zero => exact Machine.zero_correct b D E
  | succ l => exact @decide_eq_true_iff _ (positiveD b l (fun i : Option J => i.elim D E))

def separate (L : Machine A) := cover b n D (fun _ : Unit => L)

theorem separate_correct (L : Machine A) :
    separate b n D L=true ↔
      ∃ U ∈ hierarchy b A n, D.lang ⊆ U ∧ Disjoint U L.lang :=
  (cover_correct _ _ _ _).trans (single_avoid b n D.lang L.lang)

def member := separate b n D D.neg

theorem member_correct : member b n D=true ↔ D.lang ∈ hierarchy b A n := by
  unfold member separate
  rw [cover_correct,Machine.neg_lang,membership_cover]

end Automata

end Recognizer
end Cyclic
end Covering
