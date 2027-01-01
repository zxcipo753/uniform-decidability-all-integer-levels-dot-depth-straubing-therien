module

public import Covering.CyclicTarget

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000

variable {A : Type} [Fintype A] (I : Input A M) [∀ m a, Decidable (a ∈ I.alph m)] (b : Basis)
  (T : List (Book M K))


def trial (S : Finset M) (n K : ℕ) (h : 1 ≤ K) (l : List (Code M K n)) :=
  let a := l.map (Book.read n)
  scan I b a n [] a && decide (target a S h)

def finiteTrial {X : Type} (U : Finset X) (p : X → Bool) := decide (∃ x ∈ U, p x=true)

def attempts (S : Finset M) (n j : ℕ) : Bool :=
  let U := (Finset.univ : Finset (Code M (j+1) n))
  finiteTrial (Codes.forests U (j+1)) (trial I b S n (j+1) (by omega))

theorem enough (w c : Sizes) (n m : ℕ) :
    ∃ j, m ≤ j ∧ ∀ i < n, w i ≤ j+1 ∧ c i ≤ j+1 := by
  induction n with
  | zero => exact ⟨m,le_rfl,by intros; omega⟩
  | succ n ih =>
    obtain ⟨j,e,h⟩ := ih
    refine ⟨max j (max (w n) (c n)),by omega,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with d|rfl
    · specialize h i d
      omega
    omega

theorem attempts_sound (S : Finset M) (l j : ℕ) (h : attempts I b S (1+l) j=true) :
    Pointlike (positive b A l).compare I.μ S := by
  unfold attempts finiteTrial at h
  obtain ⟨t,_,p⟩ := of_decide_eq_true h
  obtain ⟨q,d⟩ := Bool.and_eq_true_iff.mp p
  let T := t.map (Book.read (1+l))
  have g : accepted I b (1+l) (rows T) := by
    intro a s v e
    exact scan_sound I b T [] T q a s v e
  rw [Nat.add_comm 1 l] at g
  exact query_sound I b g S (target_sound S _ (of_decide_eq_true d))

theorem attempts_spec (S : Finset M) (ne : S.Nonempty) (l : ℕ) :
    (∃ j, attempts I b S (1+l) j=true) ↔ Pointlike (positive b A l).compare I.μ S := by
  constructor
  · rintro ⟨j,h⟩
    exact attempts_sound I b S l j h
  intro h
  obtain ⟨w,c,_,T,_,_,f,a,m,g⟩ := (candidate_spec I b l S ne).mp h
  obtain ⟨j,len,sizes⟩ := enough w c (1+l) T.length
  obtain ⟨v,e⟩ := encode_rows I b sizes f
  let L := v.map (Book.read (1+l))
  have len' : v.length ≤ j := by rw [← e] at len; simpa [rows] using len
  refine ⟨j,?_⟩
  unfold attempts finiteTrial
  apply decide_eq_true
  refine ⟨v,Codes.forest_mem _ v (Nat.le_succ_of_le len') (fun _ _ => Finset.mem_univ _),?_⟩
  apply Bool.and_eq_true_iff.mpr
  exact ⟨scan_complete I b L sizes (e.symm ▸ f) [] L rfl,
    decide_eq_true (target_complete S _ a g (T := L) (e.symm ▸ m))⟩

end Recognizer
end Cyclic
end Covering
