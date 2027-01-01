module

public import Covering.CyclicUpper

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
  (T : List (Book M K))


deriving instance DecidableEq for Free.Basis

instance emptyD (x : M) : Decidable (I.alph x=∅) :=
  decidable_of_iff (∀ a : A, a ∉ I.alph x) (by simp [Set.ext_iff])

instance alphD (x y : M) : Decidable (I.alph x ⊆ I.alph y) :=
  decidable_of_iff (∀ a : A, a ∈ I.alph x → a ∈ I.alph y) Iff.rfl

instance sameD (x y : M) : Decidable (sameBase I b x y) := by
  unfold sameBase
  infer_instance

def lowD (r : Book M K) (k : ℕ) (p : Plan M K k) :
    Decidable (bottom I b (rows T) k r.row (Lang p)) := by
  unfold bottom
  refine inspect p (fun v => sameBase I b v.1.1.2.2.1 r.m ∧ mentioned T k v.1) _ ?_
  intro t v e
  rw [e.1,mention_eq]
  rfl

def constantAt (m : M) (k : ℕ) (v : View M K k) :=
  m ∈ v.1.2.2.2 ∧ m ∈ v.2.2.2

instance (m : M) (k) (v : View M K k) : Decidable (constantAt m k v) := by
  unfold constantAt
  infer_instance

omit [Monoid M] in
theorem constant_eq (m : M) (k) (t : Br M k) :
    constantAt m k (obs K t) ↔ everywhere (uniform m k) t := by
  classical
  obtain ⟨x,l⟩ := t
  unfold constantAt obs viewed seen below
  rw [everywhere_node]
  exact and_congr (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
    (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))

def atomD (s : Book M K) (n : ℕ) : Decidable (atomTest I b (rows T) n s.row) := by
  let okay (k : ℕ) (t : Br M k) :=
    ((b = .dd ∨ k+1 < n) ∧ everywhere (uniform s.row.m k) t) ∨
    (b = .st ∧ n=k+1 ∧ I.alph s.row.m ⊆ I.alph (Cyclic.label k t.root) ∧
      ∃ g, listed (rows T) (k+1) (g,t))
  letI : Decidable (∀ k < n, ∀ t ∈ s.row.L k, okay k t) := boundD n _ fun k => by
    refine inspect (s.L k) (fun v => ((b = .dd ∨ k+1 < n) ∧ constantAt s.m k v.1) ∨
      (b = .st ∧ n=k+1 ∧ I.alph s.m ⊆ I.alph v.1.1.2.2.1 ∧ mentioned T k v.1)) _ ?_
    intro t v e
    rw [e.1,constant_eq,mention_eq]
    rfl
  refine decidable_of_iff ((s.m=I.label [] ∨ ∃ a, s.m=I.label [a]) ∧
    ∀ k < n, ∀ t ∈ s.row.L k, okay k t) ?_
  constructor
  · rintro ⟨h,p⟩
    rcases h with m|⟨a,m⟩
    · exact ⟨[],.inl rfl,m,p⟩
    exact ⟨[a],.inr ⟨a,rfl⟩,m,p⟩
  rintro ⟨_,(rfl|⟨a,rfl⟩),m,p⟩
  · exact ⟨.inl m,p⟩
  exact ⟨.inr ⟨a,m⟩,p⟩

end Recognizer
end Cyclic
end Covering
