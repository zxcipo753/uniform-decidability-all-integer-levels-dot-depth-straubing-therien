module

public import Covering.Transfer

@[expose] public section
open Set
namespace Covering
namespace Free

inductive Basis where
  | st
  | dd

variable {A J : Type}

def hierarchy (b : Basis) (A : Type) : ℕ → LanguageFamily A :=
  match b with
  | .st => straubing A
  | .dd => dotDepth A

theorem step (b : Basis) (n : ℕ) : hierarchy b A (n+1) = BP (hierarchy b A n) := by
  cases b <;> rfl

theorem union_class (b : Basis) (k : ℕ) {U V : Set (List A)}
    (h : U ∈ hierarchy b A k) (g : V ∈ hierarchy b A k) : U ∪ V ∈ hierarchy b A k := by
  cases k with
  | zero =>
    cases b with
    | st =>
      change U=∅ ∨ U=univ at h
      rcases h with rfl|rfl
      · rwa [empty_union]
      rw [univ_union]; exact Or.inr rfl
    | dd =>
      change U=∅ ∨ U={[]} ∨ U={[]}ᶜ ∨ U=univ at h
      change V=∅ ∨ V={[]} ∨ V={[]}ᶜ ∨ V=univ at g
      rcases h with rfl|rfl|rfl|rfl <;> rcases g with rfl|rfl|rfl|rfl <;>
        simp [hierarchy,dotDepth_zero]
      exact Or.inr (Or.inr (by ext w; simp; tauto))
  | succ n =>
    rw [step] at h g ⊢
    change Algebra _ _
    rw [← compl_compl (U ∪ V),compl_union]
    exact .compl (.inter (.compl h) (.compl g))

theorem single_avoid (b : Basis) (k : ℕ) (K L : Set (List A)) :
    coversWords (hierarchy b A k) K (fun _ : Unit => L) ↔
      ∃ U ∈ hierarchy b A k, K ⊆ U ∧ Disjoint U L := by
  classical
  constructor
  · rintro ⟨F,hF,hK⟩
    refine ⟨_,?_,hK,disjoint_left.mpr ?_⟩
    · clear hK
      induction F using Finset.induction_on with
      | empty =>
        simp only [Finset.notMem_empty,iUnion_of_empty,iUnion_empty]
        cases k with
        | zero => cases b <;> exact Or.inl rfl
        | succ n => rw [step]; exact Algebra.base Polynomial.empty
      | insert U F _ ih =>
        rw [Finset.set_biUnion_insert]
        exact union_class _ _ (hF U (Finset.mem_insert_self _ _)).1
          (ih (fun i hi => hF i (Finset.mem_insert_of_mem hi)))
    intro w hw hl
    obtain ⟨V,hv,k⟩ := mem_iUnion₂.mp hw
    obtain ⟨_,e⟩ := (hF V hv).2
    exact disjoint_left.mp e k hl
  rintro ⟨V,hv,k,d⟩
  refine ⟨{V},?_,by simpa using k⟩
  intro U hu
  obtain rfl := Finset.mem_singleton.mp hu
  exact ⟨hv,(),d⟩

theorem membership_cover (b : Basis) (k : ℕ) (K : Set (List A)) :
    coversWords (hierarchy b A k) K (fun _ : Unit => Kᶜ) ↔ K ∈ hierarchy b A k := by
  rw [single_avoid]
  constructor
  · rintro ⟨U,h,e,d⟩
    have f : U ⊆ K := fun _ hu => Classical.byContradiction fun k => disjoint_left.mp d hu k
    rwa [Subset.antisymm e f]
  exact fun h => ⟨_,h,Subset.rfl,disjoint_compl_right⟩

namespace Machine

def baseList : Basis → List (Machine A)
  | .st => [constant false,constant true]
  | .dd => [constant false,emptyWord A,(emptyWord A).neg,constant true]

theorem base_enum (b : Basis) : Enumerates (fun _ => baseList b) (hierarchy b A 0) := by
  have e : (emptyWord A).neg.lang = {[]}ᶜ := by rw [neg_lang,empty_word_lang]
  constructor
  · intro n D hd
    cases b <;> simp only [baseList,List.mem_cons,List.not_mem_nil,or_false] at hd
    · rcases hd with rfl|rfl
      · exact Or.inl nothing
      exact Or.inr universal
    rcases hd with rfl|rfl|rfl|rfl <;> simp [hierarchy,dotDepth_zero,nothing,universal,empty_word_lang,e]
  cases b
  · simp only [hierarchy,straubing_zero,mem_ofPred_eq]
    rintro U (rfl|rfl)
    · exact ⟨0,_,List.mem_cons_self,nothing⟩
    exact ⟨0,_,List.mem_cons_of_mem _ List.mem_cons_self,universal⟩
  simp only [hierarchy,dotDepth_zero,mem_ofPred_eq]
  rintro U (rfl|rfl|rfl|rfl)
  · exact ⟨0,constant false,by simp [baseList],nothing⟩
  · exact ⟨0,emptyWord A,by simp [baseList],empty_word_lang⟩
  · exact ⟨0,_,by simp [baseList],e⟩
  exact ⟨0,constant true,by simp [baseList],universal⟩

variable [DecidableEq A] (b : Basis) (letters : List A)

def enumerate : ℕ → Stream A :=
  Nat.rec (fun _ => baseList b) fun _ prev =>
    layer (layer prev false (polOps letters)) true boolOps

theorem enumerates (all : ∀ a, a ∈ letters) (k : ℕ) :
    Enumerates (enumerate b letters k) (hierarchy b A k) := by
  induction k with
  | zero => exact base_enum b
  | succ k ih =>
    rw [Free.step]
    exact bool_enum (pol_enum letters all ih)

theorem stage_subset (k) {m n} (h : m ≤ n) :
    enumerate b letters k m ⊆ enumerate b letters k n := by
  cases k with
  | zero => exact List.Subset.refl _
  | succ k => exact grows h

variable [Fintype A] [Fintype J] (k : ℕ) (D : Machine A) (E : J → Machine A)

def trial (n : ℕ) := D.included (sum ((enumerate b letters k n).filter (safe E)))

theorem uniform_search (all : ∀ a, a ∈ letters) :
    (∃ n, trial b letters k D E n=true) ↔
    coversWords (hierarchy b A k) D.lang (fun j => (E j).lang) := by
  classical
  have h := enumerates b letters all k
  constructor
  · rintro ⟨n,hc⟩
    rw [trial,included_spec] at hc
    let l := (enumerate b letters k n).filter (safe E)
    refine ⟨(l.map lang).toFinset,?_,?_⟩
    · intro U hu
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      obtain ⟨hd,kd⟩ := List.mem_filter.mp hd
      exact ⟨h.sound n d hd,(safe_spec E d).mp kd⟩
    intro w hw
    obtain ⟨F,hF,e⟩ := (sum_spec _ _).mp (hc hw)
    exact mem_iUnion₂.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hF,rfl⟩),e⟩
  rintro ⟨F,hF,hc⟩
  have pick (i : F) := h.full _ (hF _ i.property).1
  choose n G hg he using pick
  obtain ⟨bound,hb⟩ := (finite_range n).bddAbove
  refine ⟨bound,?_⟩
  rw [trial,included_spec]
  intro w hw
  obtain ⟨U,hu,e⟩ := mem_iUnion₂.mp (hc hw)
  let i : F := ⟨U,hu⟩
  apply (sum_spec _ _).mpr
  refine ⟨G i,List.mem_filter.mpr ⟨stage_subset b letters k (hb ⟨i,rfl⟩) (hg i),?_⟩,?_⟩
  · rw [safe_spec,he]
    exact (hF _ hu).2
  rw [he]
  exact e

omit [DecidableEq A] in
def baseDecision := D.included (sum ((baseList b).filter (safe E)))

omit [DecidableEq A] in
theorem zero_correct :
    baseDecision b D E=true ↔ coversWords (hierarchy b A 0) D.lang (fun j => (E j).lang) := by
  classical
  let l := (Finset.univ : Finset A).toList
  rw [← uniform_search b l 0 D E (fun _ => Finset.mem_toList.mpr (Finset.mem_univ _))]
  exact ⟨fun h => ⟨0,h⟩,fun ⟨_,h⟩ => h⟩

variable [DecidableEq J]
def third : Bool :=
  match b with
  | .st => stEngine D E
  | .dd => ddEngine D E

theorem third_correct :
    third b D E=true ↔ coversWords (hierarchy b A 3) D.lang (fun j => (E j).lang) := by
  cases b
  · exact st_engine_correct D E
  exact dd_engine_correct D E

end Machine
end Free
end Covering
