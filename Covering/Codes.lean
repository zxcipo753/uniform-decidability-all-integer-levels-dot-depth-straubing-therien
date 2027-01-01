module

public import Covering.Bound

@[expose] public section
open Set
namespace Covering
namespace Codes
variable {M B C : Type}

def sets (f : B → C) (s : Finset B) : Set C := f '' (s : Set B)

theorem all_mem {f : B → C} {s : Finset B} {p : C → Prop} :
    (∀ a ∈ sets f s, p a) ↔ ∀ b ∈ s, p (f b) := by
  simp [sets]

theorem ex_mem {f : B → C} {s : Finset B} {p : C → Prop} :
    (∃ a ∈ sets f s, p a) ↔ ∃ b ∈ s, p (f b) := by
  simp [sets]

theorem sets_inj {f : B → C} (hf : Function.Injective f) :
    Function.Injective (sets f) :=
  fun _ _ h => Finset.coe_injective (image_injective.mpr hf h)

theorem sets_onto [Finite B] {f : B → C} (hf : Function.Surjective f) :
    Function.Surjective (sets f) := by
  intro s
  exact ⟨(Set.toFinite (f ⁻¹' s)).toFinset, by simp [sets,image_preimage_eq _ hf]⟩

theorem coe_onto [Finite M] : Function.Surjective (fun s : Finset M => (s : Set M)) :=
  fun s => ⟨(Set.toFinite s).toFinset,by simp⟩

def good (E : Finset (Finset M)) :=
  (∀ S ∈ E, S.Nonempty) ∧ (∀ S ∈ E, ∀ T : Finset M, T.Nonempty → T ⊆ S → T ∈ E)

instance [DecidableEq M] [Fintype M] : DecidablePred (@good M) :=
  fun _ => by unfold good; infer_instance

abbrev Fam (M : Type) := {E : Finset (Finset M) // good E}

variable [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
theorem good_iff (E : Finset (Finset M)) :
    good E ↔ (∀ S ∈ sets (fun s : Finset M => (s : Set M)) E, S.Nonempty) ∧
      (∀ S ∈ sets (fun s : Finset M => (s : Set M)) E, ∀ T : Set M, T.Nonempty →
        T ⊆ S → T ∈ sets (fun s : Finset M => (s : Set M)) E) := by
  rw [all_mem,all_mem]
  simp only [good,(coe_onto (M := M)).forall,Finset.coe_nonempty,Finset.coe_subset,sets,mem_image,Finset.coe_inj,Finset.mem_coe,exists_eq_right]

def fam (E : Fam M) : Families M :=
  ⟨sets (fun s : Finset M => (s : Set M)) E.val,(good_iff E.val).mp E.property⟩

omit [DecidableEq M] in
theorem fam_bij : Function.Bijective (fam (M := M)) := by
  refine ⟨fun _ _ h => Subtype.ext (sets_inj (f := fun s : Finset M => (s : Set M))
    Finset.coe_injective (congrArg Subtype.val h)),?_⟩
  rintro ⟨E,hE⟩
  obtain ⟨s,rfl⟩ := sets_onto coe_onto E
  exact ⟨⟨s,(good_iff _).mpr hE⟩,rfl⟩

def height (M : Type) [Fintype M] [DecidableEq M] := Fintype.card (M × Fam M)

theorem height_eq : height M = H M := by
  unfold height H
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.prodCongr (Equiv.refl M) (Equiv.ofBijective _ fam_bij))

abbrev Col (M : Type) [Fintype M] [DecidableEq M] := M × Fam M × Fin (height M + 1)

def col (a : Col M) : Color M :=
  ⟨a.1,fam a.2.1,⟨a.2.2.val,by rw [← height_eq]; exact a.2.2.isLt⟩⟩

theorem col_bij : Function.Bijective (col (M := M)) := by
  constructor
  · rintro ⟨a,A,i⟩ ⟨b,B,j⟩ h
    exact Prod.ext (congrArg Color.label h)
      (Prod.ext (fam_bij.1 (congrArg Color.upper h))
        (Fin.ext (congrArg (fun c => c.level.val) h)))
  rintro ⟨a,E,⟨i,hi⟩⟩
  obtain ⟨s,rfl⟩ := fam_bij.2 E
  exact ⟨(a,s,⟨i,by rw [height_eq]; exact hi⟩),rfl⟩

class Inspect (E : Families M) where
  test : ∀ s : Finset M, Decidable ((s : Set M) ∈ E.val)

instance (E : Fam M) : Inspect (fam E) where
  test s := decidable_of_iff (s ∈ E.val) (by simp [fam,sets])

instance (s : Finset M) : Inspect (Families.down (s : Set M)) where
  test t := decidable_of_iff (t.Nonempty ∧ t ⊆ s) (by simp [Families.down])

instance (m : M) : Inspect (Families.down {m}) :=
  by simpa only [Finset.coe_singleton] using (inferInstance : Inspect (Families.down (({m} : Finset M) : Set M)))

instance (E : Families M) [Inspect E] (s : Finset M) :
    Decidable ((s : Set M) ∈ E.val) := Inspect.test s

instance (E F : Families M) [Inspect E] [Inspect F] : Decidable (E ≤ F) :=
  decidable_of_iff (∀ s : Finset M, (s : Set M) ∈ E.val → (s : Set M) ∈ F.val)
    (coe_onto.forall (p := fun s => s ∈ E.val → s ∈ F.val)).symm

instance (E F : Families M) [Inspect E] [Inspect F] : Decidable (E = F) :=
  decidable_of_iff (E ≤ F ∧ F ≤ E) le_antisymm_iff.symm

variable [Monoid M]

instance (E F : Families M) [Inspect E] [Inspect F] : Inspect (E * F) where
  test s := decidable_of_iff (s.Nonempty ∧ ∃ u : Finset M, (u : Set M) ∈ E.val ∧
    ∃ v : Finset M, (v : Set M) ∈ F.val ∧ ∀ x ∈ s, ∃ i ∈ u, ∃ j ∈ v, i*j=x) (by
      change _ ↔ (s : Set M) ∈ familyMul E.val F.val
      simp only [familyMul,mem_ofPred_eq,(coe_onto (M := M)).exists,Finset.coe_nonempty,Set.subset_def,setMul,Finset.mem_coe])

instance (a b : Col M) : Decidable (Color.below (col a) (col b)) := by
  exact decidable_of_iff (a.1=b.1 ∧ a.2.2=b.2.2 ∧ fam a.2.1 ≤ fam b.2.1)
    (by simp only [Color.below,col,Fin.ext_iff])

instance (a b c : Col M) : Decidable (Color.product (col a) (col b) (col c)) := by
  exact decidable_of_iff (a.1=b.1*c.1 ∧ a.2.2=b.2.2 ∧ a.2.2=c.2.2 ∧
    fam a.2.1 ≤ fam b.2.1 * fam c.2.1) (by simp only [Color.product,col,Fin.ext_iff])

instance (m : M) (a : Col M) : Decidable (atomColor m (col a)) := by
  unfold atomColor col
  dsimp only
  infer_instance

end Codes
end Covering
