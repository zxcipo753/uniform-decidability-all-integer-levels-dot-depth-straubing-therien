module

public import Covering.GridPaint
public import Covering.ProjectedRange

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
noncomputable section

variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}
open Projected
variable {J : Dictionary M c n} {L : J.PaintLaw}

structure Palette (L : J.PaintLaw) where
  dense : J.denseCode
  Z : Type
  ord : PartialOrder Z
  fin : Finite Z
  proj : J.Paint → Z
  mono : ∀ a b, below a b → proj a ≤ proj b
  onto : Function.Surjective proj
  prod : Z → Z → Z → Prop
  law : L.op.Projection proj prod
  bound : ℕ
  size : Nat.card Z ≤ bound
  kept : J.Paint → Prop
  reflect : ∀ a, kept a → ∀ b, proj a ≤ proj b → below a b

attribute [instance] Palette.ord Palette.fin
namespace Palette
variable (R : Palette L) (K : ℕ)

def tables := closedTests R.Z K
abbrev Table := ↥(R.tables K)

def see (d : Limit M c n) : R.Table K :=
  ⟨scan R.proj K (J.present d),closed_observe _ _ _⟩

theorem see_value (P : J.Written) :
    (R.see K (J.value P)).val = scan R.proj K P := by
  have e : language permits (J.present (J.value P)) = language permits P :=
    (J.present_eq _).symm.trans (congrArg Subtype.val (J.recover R.dense _))
  apply le_antisymm
  · exact (scan_le _ _ _ _).mpr (observe_mono _ _ R.mono e.le)
  exact (scan_le _ _ _ _).mpr (observe_mono _ _ R.mono e.ge)

theorem see_onto : Function.Surjective (R.see K) := by
  intro a
  obtain ⟨P,h⟩ := realize_tests _ R.onto a.property
  exact ⟨J.value P,Subtype.ext ((R.see_value K P).trans h.symm)⟩

theorem see_mono : Monotone (R.see K) := by
  intro a b h
  have k : (J.languageAt a).val ⊆ (J.languageAt b).val := (J.iso_order _ _).mpr h
  rw [J.present_eq,J.present_eq] at k
  exact (scan_le _ _ _ _).mpr (observe_mono _ _ R.mono k)

def fitsGoal (P : J.Written) := (∀ t ∈ P, vertices t ≤ K) ∧ ∀ x, occurs P x → R.kept x

def goal (a : Limit M c n) := ∃ P, J.value P = a ∧ R.fitsGoal K P

theorem reflects {a b} (g : R.goal K a) (h : R.see K a ≤ R.see K b) : a ≤ b := by
  obtain ⟨P,rfl,sz,m⟩ := g
  change (R.see K (J.value P)).val ≤ scan R.proj K (J.present b) at h
  rw [R.see_value] at h
  have le := observe_reflect R.proj K sz (fun x k => R.reflect x (m x k)) ((scan_le _ _ _ _).mp h)
  rw [← J.present_eq] at le
  exact (J.assemble_mono (a := ⟨_,language_lower P⟩) (b := J.languageAt b) le).trans_eq
    (J.rebuild b)

def forget (s : Set (Projected.Tests R.Z K)) : Set (Template (Set R.Z)) :=
  {t | ∃ h, (⟨t,h⟩ : Projected.Tests R.Z K) ∈ s}

theorem forget_scan (P : J.Written) :
    R.forget K (scan R.proj K P) = observe R.proj K P := by
  ext t
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨h.1,h⟩⟩

def multiply (a b : R.Table K) : Set (Projected.Tests R.Z K) :=
  {t | t.val ∈ templateProduct (pairSet R.prod) (R.forget K a.val) (R.forget K b.val)}

theorem see_product (a b : Limit M c n) :
    (R.see K (a*b)).val = R.multiply K (R.see K a) (R.see K b) := by
  have e : a*b = J.value (L.op.tensor (J.present a) (J.present b)) := by
    rw [L.tensor_value,value_present,value_present]
  rw [e,R.see_value]
  change _ = {t : Projected.Tests R.Z K | t.val ∈ templateProduct (pairSet R.prod)
    (R.forget K (scan R.proj K (J.present a))) (R.forget K (scan R.proj K (J.present b)))}
  rw [forget_scan,forget_scan,← product_observe L.op R.proj R.prod R.law]
  rfl

theorem multiply_mem (a b : R.Table K) : R.multiply K a b ∈ R.tables K := by
  obtain ⟨x,rfl⟩ := R.see_onto K a
  obtain ⟨y,rfl⟩ := R.see_onto K b
  rw [← see_product]
  exact (R.see K _).property

instance : Mul (R.Table K) := ⟨fun a b => ⟨_,R.multiply_mem K a b⟩⟩

theorem see_mul (a b : Limit M c n) : R.see K (a*b) = R.see K a * R.see K b :=
  Subtype.ext (R.see_product K a b)

instance : Monoid (R.Table K) where
  one := R.see K 1
  mul_assoc a b d := by
    obtain ⟨x,rfl⟩ := R.see_onto K a
    obtain ⟨y,rfl⟩ := R.see_onto K b
    obtain ⟨z,rfl⟩ := R.see_onto K d
    simp only [← see_mul,mul_assoc]
  one_mul a := by
    obtain ⟨x,rfl⟩ := R.see_onto K a
    change R.see K 1 * R.see K x = _
    rw [← see_mul,one_mul]
  mul_one a := by
    obtain ⟨x,rfl⟩ := R.see_onto K a
    change R.see K x * R.see K 1 = _
    rw [← see_mul,mul_one]

theorem compatible {a b d e : R.Table K} (h : a ≤ b) (l : d ≤ e) : a*d ≤ b*e := by
  rintro t ⟨u,⟨i,p⟩,v,⟨j,q⟩,w⟩
  exact ⟨u,⟨i,h p⟩,v,⟨j,l q⟩,w⟩

def hom : Limit M c n →* R.Table K := ⟨⟨R.see K,rfl⟩,R.see_mul K⟩

theorem table_size : Nat.card (R.Table K) ≤ 2^count R.bound K :=
  (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans
    (subsets_bound K R.Z _ R.size)

end Palette
end
end Dictionary
end Grid
end Covering
