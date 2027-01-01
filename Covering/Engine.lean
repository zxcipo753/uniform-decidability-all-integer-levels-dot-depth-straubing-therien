module

public import Covering.Guesses
public import Covering.Equations

@[expose] public section
open Set
namespace Covering
namespace Free
namespace Machine
open Codes
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 1000000
variable {A J : Type} [DecidableEq A] [Fintype A] [DecidableEq J] [Fintype J]
variable (D : Option J → Machine A)

def short : Set (Label D) := insert 1 (range fun i => (simultaneous D).label [i])

instance : DecidablePred (fun m => m ∈ short D) := fun m =>
  decidable_of_iff (m=1 ∨ ∃ a : A, (simultaneous D).label [a]=m) Iff.rfl

instance (m n : Label D) :
    Decidable ((simultaneous D).alph m=(simultaneous D).alph n) :=
  decidable_of_iff (m.seen=n.seen) Finset.coe_inj.symm

def certificateStage : Finset (Label D) → ℕ → Bool :=
  positive (short D) (simultaneous D).alph

theorem pos (U : Finset (Label D)) (hu : U.Nonempty) :
    (∃ n, certificateStage D U n=true) ↔
    hasCertificate (insert 1 (range fun i => (simultaneous D).label [i]))
      (simultaneous D).alph (U : Set (Label D)) := by
  rw [certificateStage,positive_iff]
  unfold short
  rw [← (simultaneous D).short_labels]
  constructor
  · rintro ⟨m,k,G,_,h⟩
    exact ⟨Fin m,inferInstance,G,k,strong_sound h⟩
  intro h
  exact (simultaneous D).strong_complete U hu (((simultaneous D).certificate_test hu).mpr h)

def stThree (letters : List A) (all : ∀ a, a ∈ letters) : Bool :=
  dfaSearch D letters (certificateStage D)
    (dfa_search_spec D letters all (certificateStage D) (pos D)).choose

theorem st_three_spec (letters : List A) (all : ∀ a, a ∈ letters) :
    stThree D letters all=true ↔
    coversWords (straubing A 3) (D none).lang (fun j => (D (some j)).lang) :=
  (dfa_search_spec D letters all (certificateStage D) (pos D)).choose_spec

def stDecision : Decidable (coversWords (straubing A 3) (D none).lang
    (fun j => (D (some j)).lang)) :=
  Trunc.recOnSubsingleton (C := fun _ => Decidable (coversWords (straubing A 3)
    (D none).lang (fun j => (D (some j)).lang))) (Fintype.truncEquivFin A) fun e =>
    let letters := (List.finRange (Fintype.card A)).map e.symm
    have all : ∀ a, a ∈ letters := fun a =>
      List.mem_map.mpr ⟨e a,List.mem_finRange _,e.symm_apply_apply _⟩
    decidable_of_iff _ (st_three_spec D letters all)

def stEngine : CoverEngine A :=
  fun {_} _ _ K L => @decide _ (stDecision (fun i => i.elim K L))

theorem st_engine_correct : correctEngine (straubing A 3) stEngine := by
  intro J _ _ K L
  exact @decide_eq_true_iff _ (stDecision (fun i => i.elim K L))

theorem st_equations (K : Machine A) : K.equations stEngine=true ↔
    (∀ e s t, e*e=e → K.Cpair (straubing A 3) e s → pairEquation e s t) ∧
    ∀ q r s t e f, e*e=e → f*f=f → K.Cset (straubing A 3) {q,r,s,t,e,f} →
      setEquation q r s t e f :=
  K.equations_spec st_engine_correct

end Machine
end Free
end Covering
