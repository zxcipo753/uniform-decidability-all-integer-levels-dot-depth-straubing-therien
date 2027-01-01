module

public import Covering.Correspondence

@[expose] public section
open Set
namespace Covering
namespace Free

variable {A B D : Type} [Finite A] [Monoid B] [Monoid D] [Finite B] [Finite D] [PartialOrder D]
    (F : Word A → B → Prop) (P : Word A → D)
    (hc : ∀ b, IsClosed {w | F w b}) (cl : ∀ e, IsClosed {w | e ≤ P w})
    (hm : ∀ x y, P (x*y)=P x*P y)
    (mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)

include hc cl hm mono in
theorem finite_enlargement :
    heightJ (univ : Set D) ≤ Nat.card D ∧
    ∀ (u : Word A) (b : B), u ∈ closure {w | Plus (fun p : Word A × B => F p.1 p.2) (w,b)} →
      stages (fullAlgebra D) F P (heightJ (univ : Set D)) u b (P u) := by
  let S : Data (Word A) B D := ⟨precision A,open_mul,F,hc,P,cl,hm,mono⟩
  exact ⟨heightJ_card _,fun u b h =>
    S.recover (factorization_forest S.R B D) ((hull_products F u b).mpr h)⟩

variable [PartialOrder B]

def bothHull (G : Word A → B → D → Prop) (w : Word A) (b : B) (e : D) :=
  ∀ T : Word A → B → D → Prop, Saturated (fullAlgebra D) T →
    (∀ x a c d, T x a d → c ≤ a → T x c d) → (∀ x a d, G x a d → T x a d) → T w b e

def bothStages : ℕ → Word A → B → D → Prop :=
  Nat.rec (bothHull (fun w b d => F w b ∧ d ≤ P w)) fun _ prev =>
    bothHull (fun w b d => prev w b d ∨
      (w*w=w ∧ b*b=b ∧ ∃ e, prev w b e ∧ e*e=e ∧ d=e*P w*e))

omit [Finite A] [Finite B] [Finite D] in
theorem bothStages_zero : bothStages F P 0 = bothHull (fun w b d => F w b ∧ d ≤ P w) := rfl
omit [Finite A] [Finite B] [Finite D] in
theorem bothStages_succ (n : ℕ) :
    bothStages F P (n+1) = bothHull (fun w b d => bothStages F P n w b d ∨
      (w*w=w ∧ b*b=b ∧ ∃ e, bothStages F P n w b e ∧ e*e=e ∧ d=e*P w*e)) := rfl

omit [Finite A] [Finite B] [Finite D] in
theorem both_includes (n) {w b c e} (h : stages (fullAlgebra D) F P n w b e) (le : c ≤ b) :
    bothStages F P n w c e := by
  induction n generalizing w b c e with
  | zero =>
    rw [stages] at h
    simp only [bothStages_zero]
    intro T ht hd add
    exact hd _ _ _ _ (h T ht fun x i j m => add x i j ⟨m.1,m.2.2⟩) le
  | succ n ih =>
    rw [stages] at h
    simp only [bothStages_succ]
    intro T ht hd add
    refine hd _ _ _ _ (h T ht ?_) le
    rintro x a d (h'|⟨hx,ha,k,hk,hi,rfl⟩)
    · exact add _ _ _ (.inl (ih h' le_rfl))
    exact add _ _ _ (.inr ⟨hx,ha,k,ih hk le_rfl,hi,rfl⟩)

include hc cl hm mono in
theorem ordered_enlargement (u : Word A) (b : B)
    (h : ∃ c, b ≤ c ∧ u ∈ closure {w | Plus (fun p : Word A × B => F p.1 p.2) (w,c)}) :
    bothStages F P (heightJ (univ : Set D)) u b (P u) := by
  obtain ⟨c,hbc,hc'⟩ := h
  exact both_includes F P _ ((finite_enlargement F P hc cl hm mono).2 u c hc') hbc

end Free
end Covering
