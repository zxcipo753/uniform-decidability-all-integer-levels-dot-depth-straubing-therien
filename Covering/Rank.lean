module

public import Covering.Enlarge
public import Mathlib.Data.Set.Card

@[expose] public section
open Set
namespace Covering
variable {D : Type} [Monoid D] [Finite D]

noncomputable def rank (a : D) := (range (fun b => a*b)).ncard

theorem rank_pos (x : D) : 0 < rank x := (ncard_pos (Set.toFinite _)).mpr ⟨_,1,rfl⟩

theorem rank_left (x y : D) : rank (x*y) ≤ rank x := by
  refine ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨z,rfl⟩
  exact ⟨y*z,(mul_assoc x y z).symm⟩

theorem rank_right (x y : D) : rank (x*y) ≤ rank y := by
  have sub : range (fun z => x*y*z) ⊆ (fun u => x*u) '' range (fun z => y*z) := by
    rintro _ ⟨z,rfl⟩
    exact ⟨y*z,⟨z,rfl⟩,(mul_assoc x y z).symm⟩
  exact (ncard_le_ncard sub).trans (ncard_image_le (Set.toFinite _))

variable [PartialOrder D]

/-- Strict growth inside the local monoid forces a smaller principal right ideal. -/
theorem rank_drop (mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
    {e f : D} (ef : e*f=f) (fe : f*e=f) (lt : e < f) : rank f < rank e := by
  refine ncard_lt_ncard ?_ (Set.toFinite _)
  constructor
  · rintro _ ⟨t,rfl⟩
    exact ⟨f*t,by simp only [← mul_assoc,ef]⟩
  intro sub
  obtain ⟨s,hs⟩ := sub (show e ∈ range (fun z => e*z) from ⟨1,mul_one _⟩)
  change f*s=e at hs
  have back (n : ℕ) : f^(n+1+1)*s=f^(n+1) := by
    rw [pow_succ,mul_assoc,hs,pow_succ,mul_assoc,fe]
  have strict : StrictMono (fun n : ℕ => f^(n+1)) := by
    apply strictMono_nat_of_lt_succ
    intro n
    induction n with
    | zero =>
      change f ^ 1 < f ^ 2
      rw [pow_one,pow_two]
      refine lt_of_le_not_ge (by simpa only [ef] using mono lt.le (le_refl f)) ?_
      intro h
      have k := mono h (le_refl s)
      rw [mul_assoc,hs,fe] at k
      exact lt.not_ge k
    | succ n ih =>
      have inc : f^(n+1+1) ≤ f^(n+1+1+1) := by
        rw [pow_succ f (n+1+1)]
        exact (le_of_eq (pow_succ f (n+1))).trans (mono ih.le le_rfl)
      refine lt_of_le_not_ge inc ?_
      intro h
      have k := mono h (le_refl s)
      rw [back (n+1),back n] at k
      exact ih.not_ge k
  exact (infinite_range_of_injective strict.injective) (Set.toFinite _)

theorem sandwich_drop (mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
    {e p : D} (idem : e*e=e) (le : e ≤ p) (escape : ¬e*p*e ≤ e) :
    rank (e*p*e) < rank e := by
  apply rank_drop mono
  · rw [← mul_assoc,← mul_assoc,idem]
  · rw [mul_assoc,idem]
  apply lt_of_le_not_ge _ escape
  simpa only [idem] using mono (mono (le_refl e) le) (le_refl e)

end Covering
