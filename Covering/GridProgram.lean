module

public import Covering.GridTables

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
open Projected Projected.Effective
namespace Palette

/-- A finite multiplication table in graph form. -/
structure Program where
  Code : Type
  enum : Fintype Code
  order : Code → Code → Bool
  product : Code → Code → Code → Bool
  unit : Code → Bool

attribute [instance] Program.enum

namespace Schema
variable (S : Schema) (K : ℕ) (L : Layout S.Z S.prod)

def greatest (a b d : TableCode L K) := productTest L K a b d ∧
  ∀ i : TableCode L K, productTest L K i b d → i.val ⊆ a.val

set_option synthInstance.maxSize 4096
instance greatestD (a b d : TableCode L K) : Decidable (greatest S K L a b d) := by
  unfold greatest
  infer_instance

def program : Program where
  Code := TableCode L K
  enum := inferInstance
  order a b := decide (a.val ⊆ b.val)
  product a b d := decide (greatest S K L a b d)
  unit a := decide (∀ b : TableCode L K, greatest S K L b a b)

end Schema


variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}

variable {J : Dictionary M c n} {P : J.PaintLaw} (R : Palette P)
  (K : ℕ) (L : Layout R.Z R.prod)

def Program.correct (D : Program) (Y : Type) [Monoid Y] [PartialOrder Y] :=
  ∃ f : D.Code → Y, Function.Bijective f ∧
    (∀ a b, D.order a b = true ↔ f a ≤ f b) ∧
    (∀ a b d, D.product a b d = true ↔ f a = f b * f d) ∧
    ∀ a, D.unit a = true ↔ f a = 1

noncomputable def signature : Schema := ⟨R.Z,R.ord,R.prod⟩

theorem greatest_iff (a b d : TableCode L K) :
    (signature R).greatest K L a b d ↔ decodeTable L K a = decodeTable L K b * decodeTable L K d := by
  constructor
  · rintro ⟨h,m⟩
    obtain ⟨x,hx⟩ := (table_bij L K).2 (decodeTable L K b * decodeTable L K d)
    have e : decodeTable L K x = decodeTable L K b * decodeTable L K d := hx
    exact le_antisymm ((product_iff L K _ _ _).mpr h)
      (e.symm.trans_le ((Effective.le_iff L K _ _).mpr (m x ((product_iff L K _ _ _).mp e.le))))
  intro h
  exact ⟨(product_iff L K _ _ _).mp h.le,fun i p => (Effective.le_iff L K _ _).mp
    (((product_iff L K _ _ _).mpr p).trans_eq h.symm)⟩

theorem table_correct : ((signature R).program K L).correct (R.Table K) := by
  refine ⟨decodeTable L K,table_bij L K,?_,?_,?_⟩
  · exact fun a b => decide_eq_true_iff.trans (Effective.le_iff L K _ _).symm
  · intro a b d
    simp only [Schema.program,decide_eq_true_iff]
    exact greatest_iff R K L a b d
  intro a
  simp only [Schema.program,decide_eq_true_iff]
  have eq (b : TableCode L K) := greatest_iff R K L b a b
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (table_bij L K).2 (1 : R.Table K)
    have e : decodeTable L K b = 1 := hb
    simpa only [e,mul_one] using ((eq b).mp (h b)).symm
  intro h b
  apply (eq b).mpr
  rw [h,one_mul]

section
variable (M : Type) [Monoid M] [Fintype M] [DecidableEq M] (c : Sizes) (K n : ℕ)

def compileTable : Program := (schema M c K n).program K (compute M c K n)

theorem compile_correct : (compileTable M c K n).correct (Q M c K n) := by
  have h (S : Schema) (e : S=semantic M c K n) (L : Layout S.Z S.prod) :
      (S.program K L).correct (Q M c K n) := by
    subst S
    exact table_correct (build M c K n) K L
  exact h _ (schema_eq M c K n) _

def construct (F : Finset (Operation.Wood (Data.ColorData M c n))) :=
  compileTable M c (Data.cutoff M c n F) n

theorem constructed (F : Finset (Operation.Wood (Data.ColorData M c n))) :
    let k := Data.cutoff M c n F
    (construct M c n F).correct (Q M c k n) ∧
      Fintype.card (construct M c n F).Code ≤ quotientBound (Fintype.card M) c k n := by
  let k := Data.cutoff M c n F
  have e := compile_correct M c k n
  refine ⟨e,?_⟩
  obtain ⟨f,hf,_⟩ := e
  have eq : Nat.card (construct M c n F).Code = Nat.card (Q M c k n) :=
    Nat.card_congr (Equiv.ofBijective f hf)
  rw [← Nat.card_eq_fintype_card,eq,← Nat.card_eq_fintype_card]
  exact (Data.finite_quotient M c n F).2.1
end
end Palette
end Dictionary
end Grid
end Covering
