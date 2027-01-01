module

public import Covering.Hierarchy

@[expose] public section
open Set
namespace Covering
namespace Free
variable {A : Type}

abbrev LanguageFamily (A : Type) := Set (Set (List A))
def trace (L : Lang A) : Set (List A) := word ⁻¹' L
def traces (B : Tests (Word A)) : LanguageFamily A := trace '' B.sets

def marked (U : Set (List A)) (a : A) (V : Set (List A)) : Set (List A) :=
  {w | ∃ i j, w=i++a::j ∧ i ∈ U ∧ j ∈ V}

inductive Polynomial (B : LanguageFamily A) : Set (List A) → Prop where
  | empty : Polynomial B ∅
  | base {U} : U ∈ B → Polynomial B U
  | union {U V} : Polynomial B U → Polynomial B V → Polynomial B (U ∪ V)
  | mark (i : A) {U V} : Polynomial B U → Polynomial B V → Polynomial B (marked U i V)

inductive Algebra (B : LanguageFamily A) : Set (List A) → Prop where
  | top : Algebra B univ
  | base {U} : U ∈ B → Algebra B U
  | inter {U V} : Algebra B U → Algebra B V → Algebra B (U ∩ V)
  | compl {U} : Algebra B U → Algebra B Uᶜ

def BP (B : LanguageFamily A) : LanguageFamily A := {U | Algebra {V | Polynomial B V} U}

def straubing (A : Type) : ℕ → LanguageFamily A :=
  Nat.rec {U | U=∅ ∨ U=univ} fun _ prev => BP prev

theorem straubing_zero (A : Type) : straubing A 0 = {U | U=∅ ∨ U=univ} := rfl
theorem straubing_succ (A : Type) (n : ℕ) : straubing A (n+1) = BP (straubing A n) := rfl

def dotDepth (A : Type) : ℕ → LanguageFamily A :=
  Nat.rec {U | U=∅ ∨ U={[]} ∨ U={[]}ᶜ ∨ U=univ} fun _ prev => BP prev

theorem dotDepth_zero (A : Type) : dotDepth A 0 = {U | U=∅ ∨ U={[]} ∨ U={[]}ᶜ ∨ U=univ} := rfl
theorem dotDepth_succ (A : Type) (n : ℕ) : dotDepth A (n+1) = BP (dotDepth A n) := rfl

theorem traces_bool (B : Tests (Word A)) :
    traces (bool B) = {U | Algebra (traces B) U} := by
  ext L
  constructor
  · rintro ⟨U,h,rfl⟩
    change B.Boolean U at h
    change Algebra (traces B) (trace U)
    induction h with
    | top => exact .top
    | test h => exact .base ⟨_,h,rfl⟩
    | inter _ _ a b => exact .inter a b
    | compl _ a => exact .compl a
  intro h
  change Algebra (traces B) L at h
  induction h with
  | top => exact ⟨_,Tests.Boolean.top,rfl⟩
  | base h =>
    obtain ⟨_,h,rfl⟩ := h
    exact ⟨_,Tests.Boolean.test h,rfl⟩
  | inter _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,Tests.Boolean.inter h k,rfl⟩
  | compl _ a =>
    obtain ⟨_,h,rfl⟩ := a
    exact ⟨_,Tests.Boolean.compl h,rfl⟩

variable [Finite A]
theorem trace_mark (i : A) (U V : Lang A) :
    trace (mark U i V) = marked (trace U) i (trace V) := Set.ext fun _ => finite_mark i _

theorem traces_pol (B : Tests (Word A)) :
    traces (pol B) = {U | Polynomial (traces B) U} := by
  classical
  ext L
  constructor
  · rintro ⟨U,h,rfl⟩
    change Polynomial (traces B) (trace U)
    obtain ⟨s,hs,rfl⟩ := pol_iff_finite_union.mp h
    clear h
    have mono (V) (hv : Monomial B V) : Polynomial (traces B) (trace V) := by
      induction hv with
      | gap k => exact .base ⟨_,k,rfl⟩
      | step i k _ ih => rw [trace_mark]; exact .mark i (.base ⟨_,k,rfl⟩) ih
    induction s using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]; exact .empty
    | @insert U s _ ih =>
      rw [Finset.set_biUnion_insert]
      exact .union (mono U (hs _ (Finset.mem_insert_self _ _)))
        (ih fun _ e => hs _ (Finset.mem_insert_of_mem e))
  intro h
  change Polynomial (traces B) L at h
  induction h with
  | empty => exact ⟨_,pol_empty _,rfl⟩
  | base h =>
    obtain ⟨_,h,rfl⟩ := h
    exact ⟨_,pol_gap_mem h,rfl⟩
  | union _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,pol_union h k,rfl⟩
  | mark i _ _ a b =>
    obtain ⟨_,h,rfl⟩ := a
    obtain ⟨_,k,rfl⟩ := b
    exact ⟨_,pol_mark i h k,trace_mark i _ _⟩

theorem finite_levels (n : ℕ) : traces (level A n) = straubing A n := by
  induction n with
  | zero =>
    ext U
    constructor
    · rintro ⟨_,rfl|rfl,rfl⟩
      · exact Or.inl rfl
      exact Or.inr rfl
    simp only [straubing_zero]; rw [level]
    rintro (rfl|rfl)
    · exact ⟨∅,Or.inl rfl,rfl⟩
    exact ⟨univ,Or.inr rfl,rfl⟩
  | succ n ih =>
    rw [level]; simp only [straubing_succ]; rw [traces_bool,traces_pol,ih]
    rfl

def coversWords {J : Type} (B : LanguageFamily A) (K : Set (List A)) (L : J → Set (List A)) :=
  ∃ F : Finset (Set (List A)), (∀ U ∈ F, U ∈ B ∧ ∃ j, Disjoint U (L j)) ∧
    K ⊆ ⋃ U ∈ F, U

omit [Finite A] in
theorem covers_trace {J : Type} (B : Tests (Word A)) (K : Lang A) (L : J → Lang A) :
    B.Covers word K L ↔ coversWords (traces (bool B)) (trace K) (fun j => trace (L j)) := by
  classical
  constructor
  · rintro ⟨F,hf,h⟩
    refine ⟨F.image trace,?_,?_⟩
    · intro U hu
      obtain ⟨V,hv,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨a,j,b⟩ := hf V hv
      exact ⟨⟨V,a,rfl⟩,j,disjoint_left.mpr fun {w} => b w⟩
    intro w hw
    obtain ⟨V,hv,e⟩ := h w hw
    exact mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem trace hv,e⟩
  rintro ⟨F,hf,h⟩
  have lift (i : F) : ∃ U, B.Boolean U ∧ trace U=i.val := (hf _ i.property).1
  choose U hb he using lift
  refine ⟨Finset.univ.image U,?_,?_⟩
  · intro V hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,d⟩ := (hf _ i.property).2
    rw [← he] at d
    exact ⟨hb i,j,fun _ e => disjoint_left.mp d e⟩
  intro w hw
  obtain ⟨V,hv,e⟩ := mem_iUnion₂.mp (h hw)
  refine ⟨_,Finset.mem_image_of_mem U (Finset.mem_univ ⟨V,hv⟩),?_⟩
  change w ∈ trace (U ⟨V,hv⟩)
  rwa [he]

end Free
end Covering
