module

public import Covering.GridExecutable

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
open Projected Projected.Effective
namespace Palette

structure Schema where
  Z : Type
  ord : PartialOrder Z
  prod : Z → Z → Z → Prop
attribute [instance] Schema.ord

namespace Schema
variable (S : Schema) (K : ℕ)

abbrev Book := ↥(closedTests S.Z K)

def unpack (a : S.Book K) := {t | ∃ h, (⟨t,h⟩ : Projected.Tests S.Z K) ∈ a.val}

def lowerProd (a b d : S.Book K) :=
  a.val ⊆ {t | t.val ∈ templateProduct (pairSet S.prod) (S.unpack K b) (S.unpack K d)}

def extend (g : ℕ) : Schema where
  Z := Slice (Fin (g+1)) (S.Z × S.Book K)
  ord := inferInstance
  prod a b d := a.tag=b.tag ∧ a.tag=d.tag ∧ S.prod a.data.1 b.data.1 d.data.1 ∧
    S.lowerProd K a.data.2 b.data.2 d.data.2

variable (L : Layout S.Z S.prod)

theorem unpack_code (a : TableCode L K) :
    S.unpack K (readTable L K a) = Codes.sets (fun i : Index L K => view L i.val) a.val := by
  ext t
  constructor
  · rintro ⟨h,i,m,e⟩
    exact ⟨i,m,congrArg Subtype.val e⟩
  rintro ⟨i,m,rfl⟩
  exact ⟨(Effective.test L K i).property,i,m,rfl⟩

theorem lower_iff (a b d : TableCode L K) :
    S.lowerProd K (readTable L K a) (readTable L K b) (readTable L K d) ↔ productTest L K a b d := by
  unfold lowerProd
  rw [Set.subset_def]
  change (∀ t ∈ Codes.sets (Effective.test L K) a.val, _) ↔ _
  rw [Codes.all_mem]
  simp only [Set.mem_ofPred_eq,templateProduct,unpack_code,Codes.ex_mem]
  rfl

def codeNext (g : ℕ) : Layout (S.extend K g).Z (S.extend K g).prod :=
  nextLayout L K g (S.lowerProd K) (S.lower_iff K L)

end Schema

variable (M : Type) [Monoid M] [Fintype M] [DecidableEq M] (c : Sizes) (K : ℕ)

def schema : ℕ → Schema
  | 0 => ⟨Grid.Col (top M),inferInstance,Grid.times⟩
  | n+1 => (schema n).extend K (c n)

def compute : (n : ℕ) → Layout (schema M c K n).Z (schema M c K n).prod
  | 0 => firstLayout M c
  | n+1 => (schema M c K n).codeNext K (compute n) (c n)

noncomputable def semantic (n : ℕ) : Schema :=
  ⟨(build M c K n).Z,(build M c K n).ord,(build M c K n).prod⟩

omit [DecidableEq M] in
theorem schema_eq (n : ℕ) : schema M c K n = semantic M c K n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [schema,ih]
    rfl

end Palette
end Dictionary
end Grid
end Covering
