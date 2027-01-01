module

public import Covering.GridBranches

@[expose] public section
open Set
namespace Covering
namespace Grid
open Presentation Free

variable {M : Type} [Monoid M] [Finite M] {A : Type} [Finite A]

abbrev Vary (M : Type) [Monoid M] [Finite M] (c : Sizes) (n : ℕ) :=
  Σ w : Sizes, Col (sorts M w c n)

variable (I : Input A M) (b : Basis) (n j : ℕ)

theorem color_persistence (c : Sizes) (x : Word A) :
    ∃ U : Set (Word A), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ w a,
      (eval I b w c n j).holds y a → (eval I b w c n j).holds x a := by
  let J := Dictionary.all M c n
  let code (v : Vary M c n) := J.code v.1 v.2
  let r (v z : Vary M c n) := rawLe J.X.rel (code v) (code z)
  let ok (y : Word A) (v : Vary M c n) := (eval I b v.1 c n j).holds y v.2
  have wqo : WellQuasiOrdered r := fun f => raw_wqo J.X.wqo (code ∘ f)
  have down : ∀ y a d, r a d → ok y d → ok y a := by
    rintro y ⟨w,a⟩ ⟨v,d⟩ e h
    let z : Sizes := w ⊔ v
    have p : w ≤ z := le_sup_left
    have q : v ≤ z := le_sup_right
    have k := trans_of (rawLe J.X.rel) (J.stable p a).2
      (trans_of (rawLe J.X.rel) e (J.stable q d).1)
    exact (lift_truth I b p le_rfl n j y a).mpr ((eval I b z c n j).lower
      ((lift_truth I b q le_rfl n j y d).mp h) ((J.test _ _ _).mp k))
  obtain ⟨U,o,m,k⟩ := persistent wqo ok (fun a => (eval I b a.1 c n j).fiber a.2) down x
  exact ⟨U,o,m,fun y hy w a => k y hy ⟨w,a⟩⟩

theorem bounded_persistence (β : Sizes) (x : Word A) :
    ∃ U : Set (Word A), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ w c r, within β n r →
      supported I b w c n j y r → supported I b w c n j x r := by
  obtain ⟨U,o,m,k⟩ := color_persistence I b n j β x
  refine ⟨U,o,m,?_⟩
  rintro y hy w c r ok ⟨a,h,e⟩
  let d : Sizes := β ⊓ c
  have dc : d ≤ c := inf_le_right
  have db : d ≤ β := inf_le_left
  obtain ⟨z,le,g⟩ := narrow_req β dc (fun _ => le_rfl) n r a ok e
  have small := (lift_truth I b le_rfl dc n j y z).mpr ((eval I b w c n j).lower h le)
  have next := k y hy w _ ((lift_truth I b le_rfl db n j y z).mp small)
  have prior := (lift_truth I b le_rfl db n j x z).mpr next
  exact ⟨_,(lift_truth I b le_rfl dc n j x z).mp prior,raise_req dc n z r g⟩

end Grid
end Covering
