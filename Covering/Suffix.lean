module

public import Covering.Translate

@[expose] public section
open Set
namespace Covering
namespace Free

variable {A B Q : Type}

def window (n : ℕ) (w : List A) := w.drop (w.length-n)

theorem window_app (n : ℕ) (u v : List A) :
    window n (window n u ++ v) = window n (u++v) := by
  unfold window
  rw [← List.drop_append_of_le_length (Nat.sub_le u.length n),List.drop_drop]
  simp only [List.length_append,List.length_drop]
  congr 1
  omega

theorem window_long (n : ℕ) (u v : List A) (h : n ≤ v.length) :
    window n (u++v) = window n v := by
  unfold window
  rw [List.length_append,show u.length+v.length-n=u.length+(v.length-n) by omega,← List.drop_drop,List.drop_left]

theorem window_bound (n : ℕ) (w : List A) : (window n w).length ≤ n := by
  simp only [window,List.length_drop]
  omega

abbrev Short (A : Type) (n : ℕ) := {w : List A // w.length ≤ n}

instance [Finite A] (n : ℕ) : Finite (Short A n) :=
  ((finite_lists _ (finite_univ (α := A)) n).subset (t := {w : List A | w.length ≤ n})
    (fun _ h => ⟨h,fun i _ => mem_univ i⟩)).to_subtype

theorem suffix_pol (U : Set (List A)) (hu : Polynomial (dotDepth A 0) U)
    (v : List A) : Polynomial (dotDepth A 0) {w | ∃ x ∈ U, w=x++v} := by
  induction v using List.reverseRecOn with
  | nil => simpa using hu
  | append_singleton v a ih =>
    have he : {w | ∃ x ∈ U, w=x++(v++[a])} =
        marked {w | ∃ x ∈ U, w=x++v} a {[]} := by
      ext w
      constructor
      · rintro ⟨x,h,rfl⟩
        exact ⟨x++v,[],(List.append_assoc _ _ _).symm,⟨x,h,rfl⟩,rfl⟩
      rintro ⟨_,_,rfl,⟨x,h,rfl⟩,rfl⟩
      exact ⟨x,h,List.append_assoc _ _ _⟩
    rw [he]
    exact .mark _ ih (.base (Or.inr (Or.inl rfl)))

theorem local_reader [Finite A] (R : Reader A B Q) (n : ℕ)
    (reset : ∀ q r (v : List A), v.length=n → R.run q v=R.run r v) : R.Local := by
  classical
  intro q r
  let I := {v : Short A n // R.run q v.val = r}
  let U (v : I) := if v.val.val.length=n then (univ : Set (List A)) else {[]}
  let F (v : I) := {w | ∃ x ∈ U v, w=x++v.val.val}
  have e : R.endsAt q r = ⋃ v, F v := by
    ext w
    constructor
    · intro h
      let v := window n w
      let u := w.take (w.length-n)
      have eq : u++v=w := List.take_append_drop _ _
      have hu : v.length≠n → u=[] := by
        simp only [v,u,window,List.length_drop]
        intro k
        rw [show w.length-n=0 by omega,List.take_zero]
      have hr : R.run q v=r := by
        change R.run q w=r at h
        rw [← eq,Reader.run_app] at h
        by_cases hv : v.length=n
        · exact (reset q _ _ hv).trans h
        rw [hu hv] at h
        exact h
      refine mem_iUnion.mpr ⟨⟨⟨v,window_bound _ _⟩,hr⟩,u,?_,eq.symm⟩
      unfold U
      split
      · exact mem_univ _
      exact hu (by assumption)
    intro h
    obtain ⟨v,u,hu,rfl⟩ := mem_iUnion.mp h
    change R.run q (u++v.val.val)=r
    rw [Reader.run_app]
    unfold U at hu
    split at hu
    · exact (reset _ q _ (by assumption)).trans v.property
    obtain rfl := (show u=[] from hu)
    exact v.property
  rw [e]
  refine pol_Union _ fun v => suffix_pol _ (.base ?_) _
  unfold U
  split
  · exact Or.inr (Or.inr (Or.inr rfl))
  exact Or.inr (Or.inl rfl)

end Free
end Covering
