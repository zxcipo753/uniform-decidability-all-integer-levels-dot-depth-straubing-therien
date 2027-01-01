module

public import Covering.GridRecursion

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation

variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}
open Projected
variable {J : Dictionary M c n} {L : J.PaintLaw}
namespace Palette
noncomputable section
variable (R : Palette L) (K : ℕ)

theorem upper {W : Type} [TopologicalSpace W] (P : W → Limit M c n)
    (cl : ∀ d, IsClosed {x | d ≤ P x}) (q : R.Table K) :
    IsClosed {x | q ≤ R.hom K (P x)} := by
  obtain ⟨B,fin,sub,gen⟩ := finite_obstructions (limit_wqo M c n) {a | q ≤ R.hom K a}
  have eq : {x | q ≤ R.hom K (P x)} = ⋃ b ∈ B, {x | b ≤ P x} := by
    ext x
    constructor
    · intro h
      obtain ⟨b,hb,k⟩ := gen _ h
      exact mem_iUnion₂.mpr ⟨b,hb,k⟩
    intro h
    obtain ⟨b,hb,e⟩ := mem_iUnion₂.mp h
    exact le_trans (sub hb) (R.see_mono K e)
  rw [eq]
  exact fin.isClosed_biUnion fun i _ => cl i

variable (M : Type) [Monoid M] [Finite M] (c : Sizes)

theorem eventually_goal (n : ℕ)
    (ih : ∀ x, ∀ᶠ K : ℕ in atTop, (build M c K n).kept x) (P : (all M c n).Written) :
    ∀ᶠ K : ℕ in atTop, (build M c K n).fitsGoal K P := by
  classical
  let s := {x | occurs P x}
  let : Finite ↥s := (occur_finite P).to_subtype
  have labels : ∀ᶠ K : ℕ in atTop, ∀ i : ↥s, (build M c K n).kept i.val :=
    eventually_all.mpr fun i => ih _
  have sz : ∀ᶠ K : ℕ in atTop, ∀ i : ↥P, vertices i.val ≤ K :=
    eventually_all.mpr fun i => eventually_ge_atTop _
  filter_upwards [sz,labels] with K m h
  exact ⟨fun t ht => m ⟨t,ht⟩,fun x hx => h ⟨x,hx⟩⟩

theorem eventually_kept (n : ℕ) : ∀ x, ∀ᶠ K : ℕ in atTop, (build M c K n).kept x := by
  induction n with
  | zero => exact fun _ => Eventually.of_forall fun _ => trivial
  | succ n ih =>
    intro x
    let J := all M c n
    let P := J.present (J.coord x)
    filter_upwards [ih (J.splitPaint x),eventually_goal M c n ih P] with K h g
    exact ⟨h,P,J.value_present _,g⟩

theorem collected (n : ℕ) (F : Set (all M c n).Written) (fin : F.Finite) :
    ∀ᶠ K : ℕ in atTop, ∀ P ∈ F, (build M c K n).fitsGoal K P := by
  let : Finite ↥F := fin.to_subtype
  have h : ∀ᶠ K : ℕ in atTop, ∀ i : ↥F, (build M c K n).fitsGoal K i.val :=
    eventually_all.mpr fun i => eventually_goal M c n (eventually_kept M c n) i.val
  exact h.mono fun _ e _ m => e ⟨_,m⟩

end

/-- One common maximum tree size for the entire collection. -/
def colorBound (m : ℕ) (c : Sizes) (K : ℕ) : ℕ → ℕ
  | 0 => m
  | n+1 => let z := colorBound m c K n
           (c n+1)*(z*2^Projected.count z K)

def quotientBound (m : ℕ) (c : Sizes) (K n : ℕ) :=
  2^Projected.count (colorBound m c K n) K

noncomputable section
variable (M : Type) [Monoid M] [Finite M] (c : Sizes) (K n : ℕ)

theorem bound_eq : (build M c K n).bound = colorBound (Nat.card M) c K n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (c n+1)*((build M c K n).bound * 2^count (build M c K n).bound K) = _
    rw [ih,colorBound]

local instance (S : Sorts) (k : ℕ) : TopologicalSpace (D S k) := ⊥

abbrev Q := (build M c K n).Table K
def phi : Limit M c n →* Q M c K n := (build M c K n).hom K

theorem construction (F : Set (all M c n).Written)
    (h : ∀ P ∈ F, (build M c K n).fitsGoal K P) :
    Finite (Q M c K n) ∧ Nat.card (Q M c K n) ≤ quotientBound (Nat.card M) c K n ∧
    (∀ {a b d e : Q M c K n}, a ≤ b → d ≤ e → a*d ≤ b*e) ∧
    Function.Surjective (phi M c K n) ∧ Monotone (phi M c K n) ∧
    (∀ P ∈ F, ∀ s, phi M c K n ((all M c n).value P) ≤ phi M c K n s →
      (all M c n).value P ≤ s) ∧
    ∀ q : Q M c K n, IsClosed {s | q ≤ phi M c K n s} ∧
      ∀ {A : Type} [Finite A] (I : Free.Input A M) b j,
        IsClosed {x | q ≤ phi M c K n (complete I b c n j x)} := by
  let R := build M c K n
  refine ⟨inferInstance,?_,R.compatible K,R.see_onto K,R.see_mono K,?_,?_⟩
  · unfold quotientBound
    rw [← bound_eq]
    exact R.table_size K
  · exact fun P hp _ e => R.reflects K ⟨P,rfl,h P hp⟩ e
  exact fun q => ⟨R.upper K id (limit_closed c n) q,
    fun I b j => R.upper K _ (complete_closed I b c n j) q⟩

end
end Palette
end Dictionary
end Grid
end Covering
