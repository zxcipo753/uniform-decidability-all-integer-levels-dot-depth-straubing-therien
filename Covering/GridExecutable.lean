module

public import Covering.ProjectedTable

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
open Projected Projected.Effective
namespace Palette

variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}

variable {J : Dictionary M c n} {P : J.PaintLaw} {R : Palette P}
variable (L : Layout R.Z R.prod) (K : ℕ)

abbrev decodeTable (a : TableCode L K) : R.Table K := readTable L K a

theorem forget_table (a : TableCode L K) :
    R.forget K (decodeTable L K a).val =
      Codes.sets (fun i : Index L K => view L i.val) a.val := by
  ext t
  constructor
  · rintro ⟨h,i,m,e⟩
    exact ⟨i,m,congrArg Subtype.val e⟩
  rintro ⟨i,m,rfl⟩
  exact ⟨(Effective.test L K i).property,i,m,rfl⟩

theorem product_iff (a b d : TableCode L K) :
    decodeTable L K a ≤ decodeTable L K b * decodeTable L K d ↔ productTest L K a b d := by
  change Codes.sets (Effective.test L K) a.val ⊆ R.multiply K (decodeTable L K b) (decodeTable L K d) ↔ _
  rw [Set.subset_def,Codes.all_mem]
  simp only [multiply,Set.mem_ofPred_eq,templateProduct,forget_table,Codes.ex_mem]
  rfl

def leD (a b : TableCode L K) : Decidable (decodeTable L K a ≤ decodeTable L K b) :=
  decidable_of_iff _ (Effective.le_iff L K a b).symm

def mulD (a b d : TableCode L K) :
    Decidable (decodeTable L K a ≤ decodeTable L K b * decodeTable L K d) :=
  decidable_of_iff _ (product_iff L K a b d).symm

section
variable {Z : Type} [PartialOrder Z] {prod : Z → Z → Z → Prop}
  (L : Layout Z prod) (K bound : ℕ)

set_option synthInstance.maxSize 4096

abbrev NextCode := Fin (bound+1) × L.Code × TableCode L K

def readNext (a : NextCode L K bound) : (Slice (Fin (bound+1)) (Z × ↥(closedTests Z K))) :=
  ⟨a.1,L.read a.2.1,readTable L K a.2.2⟩

theorem next_bij : Function.Bijective (readNext L K bound) := by
  constructor
  · rintro ⟨i,x,y⟩ ⟨j,u,v⟩ e
    have h := congrArg (fun a : Slice (Fin (bound+1)) (Z × ↥(closedTests Z K)) => a.data) e
    exact Prod.ext (congrArg (fun a : Slice (Fin (bound+1)) (Z × ↥(closedTests Z K)) => a.tag) e)
      (Prod.ext (L.bij.1 (congrArg Prod.fst h)) ((table_bij L K).1 (congrArg Prod.snd h)))
  rintro ⟨i,x,y⟩
  obtain ⟨a,rfl⟩ := L.bij.2 x
  obtain ⟨b,rfl⟩ := (table_bij L K).2 y
  exact ⟨(i,a,b),rfl⟩

def nextLayout (rel : ↥(closedTests Z K) → ↥(closedTests Z K) → ↥(closedTests Z K) → Prop)
    (ok : ∀ a b d, rel (readTable L K a) (readTable L K b) (readTable L K d) ↔ productTest L K a b d) : Layout (Slice (Fin (bound+1)) (Z × ↥(closedTests Z K))) (fun a b d =>
      a.tag=b.tag ∧ a.tag=d.tag ∧ prod a.data.1 b.data.1 d.data.1 ∧ rel a.data.2 b.data.2 d.data.2) where
  Code := NextCode L K bound
  enum := inferInstance
  eq := inferInstance
  read := readNext L K bound
  bij := next_bij L K bound
  le a b := by
    change Decidable (a.1=b.1 ∧ L.read a.2.1 ≤ L.read b.2.1 ∧
      readTable L K a.2.2 ≤ readTable L K b.2.2)
    letI := L.le a.2.1 b.2.1
    letI := decidable_of_iff _ (Effective.le_iff L K a.2.2 b.2.2).symm
    infer_instance
  mul a b d := by
    change Decidable (a.1=b.1 ∧ a.1=d.1 ∧ prod (L.read a.2.1) (L.read b.2.1) (L.read d.2.1) ∧
      rel (readTable L K a.2.2) (readTable L K b.2.2) (readTable L K d.2.2))
    letI := L.mul a.2.1 b.2.1 d.2.1
    letI := decidable_of_iff _ (ok a.2.2 b.2.2 d.2.2).symm
    infer_instance

end

section
variable (M : Type) [Monoid M] [Fintype M] [DecidableEq M] (c : Sizes)

def firstLayout : Layout (start M c).Z (start M c).prod where
  Code := M
  enum := inferInstance
  eq := inferInstance
  read x := ⟨(),x⟩
  bij := ⟨fun _ _ e => congrArg (fun a : Grid.Col (top M) => a.data) e,
    fun a => ⟨a.data,by cases a; rfl⟩⟩
  le x y := decidable_of_iff (x=y) ⟨fun e => ⟨rfl,e⟩,fun h => h.2⟩
  mul x y z := decidable_of_iff (x=y*z) ⟨fun e => ⟨rfl,rfl,e⟩,fun h => h.2.2⟩

end
end Palette
end Dictionary
end Grid
end Covering
