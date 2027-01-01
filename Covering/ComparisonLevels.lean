module

public import Covering.Hierarchies

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Free

variable {A : Type} [Finite A]

def DD (A : Type) [Finite A] : Tests (Word A) where
  sets := {U | U=∅ ∨ U={1} ∨ U={1}ᶜ ∨ U=univ}
  clopen := by
    have unit : IsClopen ({1} : Lang A) := ⟨isClosed_singleton,isolated []⟩
    rintro _ (rfl|rfl|rfl|rfl)
    · exact isClopen_empty
    · exact unit
    · exact unit.compl
    exact isClopen_univ

def booleanLevel (b : Basis) (A : Type) [Finite A] : ℕ → Tests (Word A) :=
  Nat.rec (Basis.casesOn b (ST A) (DD A)) fun _ prev => bool (pol prev)

theorem booleanLevel_succ (b : Basis) (A : Type) [Finite A] (n : ℕ) :
    booleanLevel b A (n+1) = bool (pol (booleanLevel b A n)) := rfl

/-- Index n represents the positive class one step above Boolean level n. -/
def positive (b : Basis) (A : Type) [Finite A] (n : ℕ) := pol (booleanLevel b A n)

theorem test_trace (b : Basis) (n : ℕ) : traces (booleanLevel b A n) = hierarchy b A n := by
  induction n with
  | zero =>
    cases b with
    | st => exact finite_levels 0
    | dd =>
      have unit : trace ({1} : Lang A) = {[]} := Set.ext fun x =>
        show word x=word [] ↔ x=[] from injective.eq_iff
      have co : trace ({1}ᶜ : Lang A) = {[]}ᶜ := congrArg (·ᶜ) unit
      ext U
      constructor
      · rintro ⟨V,h,rfl⟩
        change V=∅ ∨ V={1} ∨ V={1}ᶜ ∨ V=univ at h
        rcases h with rfl|rfl|rfl|rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl unit)
        · exact Or.inr (Or.inr (Or.inl co))
        exact Or.inr (Or.inr (Or.inr rfl))
      change U ∈ dotDepth A 0 → _
      simp only [dotDepth_zero]
      rintro (rfl|rfl|rfl|rfl)
      · exact ⟨∅,.inl rfl,rfl⟩
      · exact ⟨{1},.inr (.inl rfl),unit⟩
      · exact ⟨{1}ᶜ,.inr (.inr (.inl rfl)),co⟩
      exact ⟨univ,.inr (.inr (.inr rfl)),rfl⟩
  | succ n ih =>
    rw [booleanLevel_succ,step,traces_bool,traces_pol,ih]
    rfl

theorem unit_iff (x y : Word A) : x*y=1 ↔ x=1 ∧ y=1 := by
  constructor
  · intro e
    obtain ⟨i,j,h,rfl,rfl⟩ := (words A).finite_cut (w := []) e
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  exact one_mul _

theorem base_gap (b : Basis) : Gap (booleanLevel b A 0) := by
  cases b with
  | st =>
    change Gap (ST A)
    refine ⟨Or.inr rfl,?_,?_⟩
    · rintro _ _ (rfl|rfl) (rfl|rfl) <;> simp [ST]
    rintro _ x y (rfl|rfl) h
    · contradiction
    exact ⟨univ,Or.inr rfl,univ,Or.inr rfl,mem_univ _,mem_univ _,subset_univ _⟩
  | dd =>
    change Gap (DD A)
    refine ⟨Or.inr (Or.inr (Or.inr rfl)),?_,?_⟩
    · rintro _ _ (rfl|rfl|rfl|rfl) (rfl|rfl|rfl|rfl) <;> simp [DD]
    have t : univ ∈ (DD A).sets := Or.inr (Or.inr (Or.inr rfl))
    have e : {1} ∈ (DD A).sets := Or.inr (Or.inl rfl)
    have d : {1}ᶜ ∈ (DD A).sets := Or.inr (Or.inr (Or.inl rfl))
    rintro _ x y (rfl|rfl|rfl|rfl) h
    · contradiction
    · obtain ⟨rfl,rfl⟩ := (unit_iff x y).mp h
      refine ⟨_,e,_,e,rfl,rfl,?_⟩
      rintro _ ⟨_,rfl,_,rfl,rfl⟩
      exact one_mul _
    · by_cases k : x=1
      · subst x
        rw [one_mul] at h
        refine ⟨_,t,_,d,mem_univ _,h,?_⟩
        rintro _ ⟨u,_,v,hv,rfl⟩ f
        exact hv ((unit_iff _ _).mp f).2
      refine ⟨_,d,_,t,k,mem_univ _,?_⟩
      rintro _ ⟨u,hu,v,_,rfl⟩ f
      exact hu ((unit_iff _ _).mp f).1
    exact ⟨_,t,_,t,mem_univ _,mem_univ _,subset_univ _⟩

theorem all_gaps (b : Basis) (n : ℕ) : Gap (booleanLevel b A n) := by
  induction n with
  | zero => exact base_gap _
  | succ n ih => rw [booleanLevel_succ]; exact bool_gap (pol_gap ih)

theorem all_laws (b : Basis) (n : ℕ) : ProductLaws (positive b A n).compare :=
  pol_laws (all_gaps _ _)

theorem previous {b : Basis} {n} {x y : Word A}
    (h : (positive b A (n+1)).compare.rel x y) : (positive b A n).compare.Same x y := by
  unfold positive at h
  rw [booleanLevel_succ] at h
  exact refine_bool h

theorem unit_minimal (b : Basis) (n : ℕ) (x : Word A)
    (h : (positive b A n).compare.rel x 1) : x=1 := by
  let a := Input.alphabet (A := A)
  apply a.empty_word
  apply eq_empty_of_forall_notMem
  intro i hi
  have k : subseqLang [i] ∈ (positive b A n).sets :=
    pol_mark i (pol_gap_mem (all_gaps b n).top) (pol_gap_mem (all_gaps b n).top)
  have mem := (a.letter i _).mp (h _ k ((a.letter i _).mpr hi))
  rw [a.alph_one] at mem
  exact mem

theorem simple_all (b : Basis) (n : ℕ) (ok : b = .dd ∨ 0 < n)
    (x : Word A) (hx : atom (words A) x) (y : Word A)
    (h : (positive b A n).compare.rel x y) : y=x := by
  apply pol_simple _ x hx y h
  cases n with
  | zero =>
    obtain rfl := ok.resolve_right (by omega)
    exact Or.inr (Or.inl rfl)
  | succ n =>
    rw [booleanLevel_succ]
    let a := Input.alphabet (A := A)
    have e : ({1} : Lang A) ∈ (level A 1).sets := a.at_one a.unit_test
    change (pol (ST A)).Boolean {1} at e
    have inc : ∀ V ∈ (pol (ST A)).sets, V ∈ (positive b A n).sets := by
      intro V hv
      apply pol_extend _ hv
      rintro _ (rfl|rfl)
      · exact pol_empty _
      exact pol_gap_mem (all_gaps b n).top
    suffices ∀ U, (pol (ST A)).Boolean U → (positive b A n).Boolean U from this _ e
    intro U hu
    induction hu with
    | top => exact .top
    | test k => exact .test (inc _ k)
    | inter _ _ a b => exact .inter a b
    | compl _ a => exact .compl a

theorem st_empty (x : Word A) : (pol (ST A)).compare.rel 1 x := by
  intro U hu m
  obtain ⟨T,hT,ht,sub⟩ := hu.2 _ m
  rcases decompose_ST hT with rfl|⟨l,rfl⟩
  · contradiction
  have k := (finite_subseq l []).mp ht
  have e : l=[] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero k.length_le)
  subst l
  exact sub (mem_univ _)

theorem st_letter (a : Alphabet A) (i : A) (x : Word A) :
    (pol (ST A)).compare.rel (word [i]) x ↔ i ∈ a.alph x := by
  constructor
  · exact fun h => (a.letter i x).mp (h _ (subseq_mem [i])
      ((finite_subseq [i] [i]).mpr (List.Sublist.refl _)))
  intro m U hu k
  obtain ⟨T,hT,ht,sub⟩ := hu.2 _ k
  rcases decompose_ST hT with rfl|⟨l,rfl⟩
  · contradiction
  have le := (finite_subseq l [i]).mp ht
  rcases List.sublist_singleton.mp le with rfl|rfl
  · exact sub (mem_univ _)
  exact sub ((a.letter i x).mpr m)

end Free
end Covering
