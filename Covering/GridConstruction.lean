module

public import Covering.GridData

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
noncomputable section

namespace Data
open Operation Palette
variable (M : Type) [Monoid M] [Finite M] (c : Sizes)

def decode : (n : ℕ) → ColorData M c n → (all M c n).Paint
  | 0,x => ⟨x,∅,by intro a b _ h; exact h⟩
  | n+1,x =>
    let J := all M c n
    let P := mapWood (decode n) x.2.2
    J.combinePaint (decode n x.1) x.2.1 ⟨language permits P,language_lower P⟩

def interpret (n : ℕ) (P : Wood (ColorData M c n)) :=
  (all M c n).value (mapWood (decode M c n) P)

theorem same_paint {Y X : Type} {r : X → X → Prop} {a b : Full Y X r}
    (e : a.tag=b.tag) (f : a.data=b.data) : a=b := by
  cases a
  cases b
  simp only at e f
  subst_vars
  rfl

theorem decode_onto (n : ℕ) : Function.Surjective (decode M c n) := by
  induction n with
  | zero =>
    intro y
    refine ⟨y.tag,?_⟩
    cases y with
    | mk t a h =>
      have e : a = ∅ := Set.ext fun i => Empty.elim i
      subst a
      rfl
  | succ n ih =>
    intro y
    let J := all M c n
    obtain ⟨x,hx⟩ := ih (J.splitPaint y)
    obtain ⟨P,hP⟩ := wood_onto ih (J.present (J.coord y))
    refine ⟨(x,y.tag.2,P),?_⟩
    have e : (⟨language permits (mapWood (decode M c n) P),language_lower _⟩ : J.Ideals)
        = J.part y := by
      apply Subtype.ext
      change language permits (mapWood (decode M c n) P) = _
      rw [hP,← J.present_eq]
      exact congrArg Subtype.val (J.recover (codes_full M c n) (J.part y))
    change J.combinePaint (decode M c n x) y.tag.2 _ = _
    rw [e,hx]
    cases y with
    | mk t a h =>
      have l : {i | Sum.elim (Sum.inl ⁻¹' a) (Sum.inr ⁻¹' a) i} = a := by
        ext i
        cases i <;> rfl
      exact same_paint rfl l

theorem interpret_onto (n : ℕ) : Function.Surjective (interpret M c n) := by
  intro d
  obtain ⟨P,hP⟩ := wood_onto (decode_onto M c n) ((all M c n).present d)
  exact ⟨P,by rw [interpret,hP,value_present]⟩

theorem bounded_data (K n : ℕ) (x : ColorData M c n) (h : measure M c n x ≤ K) :
    (build M c K n).kept (decode M c n x) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [measure,max_le_iff] at h
    refine ⟨ih _ h.1,mapWood (decode M c n) x.2.2,rfl,?_⟩
    exact width_ok (build M c K n) K _ _ ih _ h.2

local instance (S : Sorts) (k : ℕ) : TopologicalSpace (D S k) := ⊥

/-- The input consists entirely of finite forests of nested colors. -/
theorem finite_quotient (n : ℕ) (F : Finset (Wood (ColorData M c n))) :
    let K := cutoff M c n F
    Finite (Palette.Q M c K n) ∧ Nat.card (Palette.Q M c K n) ≤ quotientBound (Nat.card M) c K n ∧
    (∀ {a b d e : Palette.Q M c K n}, a ≤ b → d ≤ e → a*d ≤ b*e) ∧
    Function.Surjective (phi M c K n) ∧ Monotone (phi M c K n) ∧
    (∀ P ∈ F, ∀ s, phi M c K n (interpret M c n P) ≤ phi M c K n s →
      interpret M c n P ≤ s) ∧
    ∀ q : Palette.Q M c K n, IsClosed {s | q ≤ phi M c K n s} ∧
      ∀ {A : Type} [Finite A] (I : Free.Input A M) b j,
        IsClosed {x | q ≤ phi M c K n (complete I b c n j x)} := by
  let K := cutoff M c n F
  have ok : ∀ P ∈ mapWood (decode M c n) '' (F : Set _), (build M c K n).fitsGoal K P := by
    rintro _ ⟨P,hP,rfl⟩
    exact width_ok _ K _ _ (bounded_data M c K n) P (Finset.le_sup hP)
  obtain ⟨a,b,d,e,h,g,l⟩ := construction M c K n _ ok
  exact ⟨a,b,d,e,h,fun P hp => g _ ⟨P,hp,rfl⟩,l⟩

end Data
end
end Dictionary
end Grid
end Covering
