module

public import Covering.ProjectedCode

@[expose] public section
open Set
namespace Covering
namespace Presentation
namespace Projected
open Operation
open Codes
namespace Effective

variable {Z : Type} [PartialOrder Z] {prod : Z → Z → Z → Prop} (L : Layout Z prod) (K : ℕ)

abbrev Index := ↥(trees (Marks L) K)
def test (i : Index L K) : Projected.Tests Z K :=
  ⟨view L i.val,by rw [view,tree_size]; exact (tree_mem _ _).mp i.property⟩

theorem test_bij : Function.Bijective (test L K) := by
  constructor
  · exact fun _ _ e => Subtype.ext ((bij_view L).1 (congrArg Subtype.val e))
  rintro ⟨t,ht⟩
  obtain ⟨u,rfl⟩ := (bij_view L).2 t
  rw [view,tree_size] at ht
  exact ⟨⟨u,(tree_mem _ _).mpr ht⟩,rfl⟩

def ok (s : Finset (Index L K)) := sets (test L K) s ∈ closedTests Z K

theorem ok_iff (s : Finset (Index L K)) : ok L K s ↔
    (∀ i ∈ s, everywhere proper (view L i.val)) ∧
    ∀ i ∈ s, ∀ j : Index L K, Weak compares (view L j.val) (view L i.val) → j ∈ s := by
  change (∀ t ∈ sets (test L K) s, everywhere proper t.val) ∧
    (∀ t ∈ sets (test L K) s, ∀ u : Projected.Tests Z K,
      Weak compares u.val t.val → u ∈ sets (test L K) s) ↔ _
  rw [all_mem,all_mem]
  have mem (i : Index L K) : test L K i ∈ sets (test L K) s ↔ i ∈ s :=
    ⟨fun ⟨_,m,e⟩ => (test_bij L K).1 e ▸ m,fun m => ⟨i,m,rfl⟩⟩
  simp only [(test_bij L K).2.forall,mem]
  rfl

instance all_nodes (t : Tree (Marks L)) : Decidable (everywhere proper (view L t)) :=
  allD (mark L) proper (properD L) t

instance weak_nodes (t u : Tree (Marks L)) : Decidable (Weak compares (view L t) (view L u)) :=
  weakD (mark L) (mark L) compares (comparesD L) t u

set_option synthInstance.maxSize 4096 in
instance okD (s : Finset (Index L K)) : Decidable (ok L K s) :=
  decidable_of_iff _ (ok_iff L K s).symm

abbrev TableCode := {s : Finset (Index L K) // ok L K s}

def readTable (a : TableCode L K) : ↥(closedTests Z K) := ⟨_,a.property⟩

theorem table_bij : Function.Bijective (readTable L K) := by
  have h := sets_bij (test_bij L K)
  constructor
  · exact fun _ _ e => Subtype.ext (h.1 (congrArg Subtype.val e))
  rintro ⟨t,ht⟩
  obtain ⟨u,rfl⟩ := h.2 t
  exact ⟨⟨u,ht⟩,rfl⟩

theorem le_iff (a b : TableCode L K) :
    readTable L K a ≤ readTable L K b ↔ a.val ⊆ b.val := by
  change sets (test L K) a.val ⊆ sets (test L K) b.val ↔ _
  exact (Set.image_subset_image_iff (test_bij L K).1).trans Finset.coe_subset

def productTest (a b d : TableCode L K) :=
  ∀ i ∈ a.val, ∃ j ∈ b.val, ∃ k ∈ d.val,
    Joined (pairSet prod) (view L i.val) (view L j.val) (view L k.val)

instance productD (a b d : TableCode L K) : Decidable (productTest L K a b d) := by
  unfold productTest
  infer_instance

end Effective
end Projected
end Presentation
end Covering
