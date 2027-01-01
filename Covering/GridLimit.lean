module

public import Covering.GridDictionary

@[expose] public section
open Set
namespace Covering
namespace Grid
open Presentation Dictionary Free

variable (M : Type) [Monoid M] [Finite M] (c : Sizes) (n : ℕ)

/-- The inverse limit over all choices of the width vector, at fixed caps. -/
def system : Submonoid (∀ w, Piece M c n w) where
  carrier := {f | ∀ {w v} (p : w ≤ v), (Inc M c n p).homD (p n) (f v) = f w}
  one_mem' := fun _ => map_one _
  mul_mem' := by
    intro a b ha hb w v p
    change (Inc M c n p).homD (p n) (a v*b v) = a w*b w
    rw [map_mul,ha p,hb p]

abbrev Limit := ↥(system M c n)

variable {M c n}

def project (w : Sizes) : Limit M c n →* Piece M c n w where
  toFun a := a.val w
  map_one' := rfl
  map_mul' _ _ := rfl

theorem limit_mono {a b d e : Limit M c n} (h : a ≤ b) (k : d ≤ e) : a*d ≤ b*e :=
  fun w => product_mono (h w) (k w)

namespace Dictionary
variable (J : Dictionary M c n)

def languageAt (a : Limit M c n) : Presentation.Lower J.rel :=
  ⟨{x | ∃ w, ∃ t ∈ (a.val w).val, J.rel x (J.term w t)},by
    rintro x y e ⟨w,t,h,m⟩
    exact ⟨w,t,h,trans_of J.rel e m⟩⟩

theorem at_larger (a : Limit M c n) {w v : Sizes} (p : w ≤ v) (t : Test (sorts M w c n)) :
    t ∈ (a.val w).val ↔ vertices t ≤ w n ∧ (Inc M c n p).liftT t ∈ (a.val v).val := by
  rw [← a.property p]
  exact (Inc M c n p).small_iff (p n) _ _

theorem reflects {a b : Limit M c n} (m : J.languageAt a ≤ J.languageAt b) : a ≤ b := by
  intro w t ht
  obtain ⟨v,u,hu,k⟩ := m (a := J.term w t) ⟨w,t,ht,refl_of J.rel _⟩
  let z : Sizes := w ⊔ v
  have p : w ≤ z := le_sup_left
  have q : v ≤ z := le_sup_right
  have l := (at_larger a p t).mp ht
  have r := (at_larger b q u).mp hu
  have i := (a.val w).property.1 _ ht
  have j := (b.val v).property.1 _ hu
  have e := trans_of J.rel (J.same_term p i.2).2 (trans_of J.rel k (J.same_term q j.2).1)
  have h := (a.val z).property.1 _ l.2
  exact (at_larger b p t).mpr ⟨i.1,(b.val z).property.2 _ r.2 _ h.1 h.2
    ((J.terms h.2 ((b.val z).property.1 _ r.2).2).mp e)⟩

theorem iso_order (a b : Limit M c n) : J.languageAt a ≤ J.languageAt b ↔ a ≤ b := by
  refine ⟨J.reflects,?_⟩
  rintro h x ⟨w,t,ht,m⟩
  exact ⟨w,t,h w ht,m⟩

end Dictionary

theorem limit_wqo (M : Type) [Monoid M] [Finite M] (c : Sizes) (n : ℕ) :
    WellQuasiOrdered ((· ≤ ·) : Limit M c n → _ → Prop) := by
  let J := Dictionary.all M c n
  intro a
  obtain ⟨i,j,k,h⟩ := lower_step (M := J.Y) J.X.wqo J.ideals (fun i => J.languageAt (a i))
  exact ⟨i,j,k,J.reflects h⟩

variable {A : Type} [Finite A] (I : Input A M) (b : Basis) (c : Sizes) (n j : ℕ)

noncomputable def complete (x : Word A) : Limit M c n :=
  ⟨fun w => piAt I b w c n j x,fun p => (profile_restrict I b p le_rfl n j x).symm⟩

theorem complete_mul (x y : Word A) :
    complete I b c n j (x*y) = complete I b c n j x * complete I b c n j y :=
  Subtype.ext (funext fun w => all_profiles I b w c n j x y)

theorem complete_closed (a : Limit M c n) :
    IsClosed {x | a ≤ complete I b c n j x} :=
  closed_all fun w => (eval I b w c n (j+1)).upper_closed (positive b A j).compare _ (a.val w)

theorem fixed_caps (x : Word A) :
    ∃ H : ℕ, ∀ w (g : (sorts M w c n).V) (a : (sorts M w c n).B),
      (eval I b w c n (j+1)).holds x ⟨g,a⟩ → ∀ i ≥ H,
      bothStages ((eval I b w c n (j+1)).F g) (piAt I b w c n j) i x a (piAt I b w c n j x) := by
  obtain ⟨H,h⟩ := width_independent _ x (complete_mul I b c n j)
    (complete_closed I b c n j) limit_mono (limit_wqo M c n)
  refine ⟨H,?_⟩
  intro w g a k i le
  let U := eval I b w c n (j+1)
  let S := sorts M w c n
  obtain ⟨d,m,t⟩ := larger_color (U.F g) S.mono k
  exact both_includes _ _ i
    (h S.B (Piece M c n w) (U.F g) (U.closed g) (project w) (fun _ _ z => z w) d t i le) m

end Grid
end Covering
