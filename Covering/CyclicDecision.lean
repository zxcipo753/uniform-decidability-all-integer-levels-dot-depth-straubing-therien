module

public import Covering.CyclicSearch

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000

variable {A : Type} [Fintype A] [DecidableEq A] (I : Input A M) [∀ m a, Decidable (a ∈ I.alph m)] (b : Basis)


variable (l : ℕ) (letters : List A) (all : ∀ a, a ∈ letters)
include all in
theorem stops (S : Finset M) (ne : S.Nonempty) :
    ∃ stop, search (attempts I b S (1+l)) (I.refuteAt b l letters S) stop=true ↔
      Pointlike (positive b A l).compare I.μ S :=
  search_spec (attempts_spec I b S ne l) (I.refute_at_spec b l letters S all)

def point (S : Finset M) : Bool :=
  if h : S.Nonempty then
    search (attempts I b S (1+l)) (I.refuteAt b l letters S) (stops I b l letters all S h).choose
  else false

theorem point_spec (S : Finset M) (ne : S.Nonempty) :
    point I b l letters all S=true ↔ Pointlike (positive b A l).compare I.μ S := by
  rw [point,dite_eq_left ne]
  exact (stops I b l letters all S ne).choose_spec

variable {J : Type} [Fintype J] [DecidableEq J] (acc : Option J → M → Bool)

theorem positive_cover :
    Tests.coverCheck acc (point I b l letters all)=true ↔
    coversWords (hierarchy b A (l+1)) {w | acc none (I.label w)=true}
      (fun j => {w | acc (some j) (I.label w)=true}) := by
  have h := I.all_cover b l (fun i => {x | acc i x=true})
  refine Iff.trans ?_ h.symm
  rw [Tests.coverCheck,decide_eq_true_eq]
  apply not_congr
  apply exists_congr
  intro f
  rw [point_spec I b l letters all _ ⟨f none,Finset.mem_image_of_mem f (Finset.mem_univ _)⟩]
  simp

namespace Automata

variable (D : Option J → Machine A)
set_option synthInstance.maxSize 32768

instance seenDec (m : Machine.Label D) (a : A) :
    Decidable (a ∈ (Machine.simultaneous D).alph m) :=
  inferInstanceAs (Decidable (a ∈ m.seen))

def positiveD : Decidable (coversWords (hierarchy b A (l+1))
    (D none).lang (fun j => (D (some j)).lang)) :=
  Trunc.recOnSubsingleton (C := fun _ => Decidable (coversWords (hierarchy b A (l+1))
    (D none).lang (fun j => (D (some j)).lang))) (Fintype.truncEquivFin A) fun e =>
    let letters := (List.finRange (Fintype.card A)).map e.symm
    have all : ∀ a, a ∈ letters := fun a =>
      List.mem_map.mpr ⟨e a,List.mem_finRange _,e.symm_apply_apply _⟩
    decidable_of_iff _ (positive_cover (Machine.simultaneous D) b l letters all (Machine.finalLabel D))

end Automata

end Recognizer
end Cyclic
end Covering
