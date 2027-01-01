module

public import Covering.Machine

@[expose] public section
open Set
namespace Covering
namespace Free
namespace Machine
variable {A : Type}

abbrev Stream (A : Type) := ℕ → List (Machine A)

structure Enumerates (s : Stream A) (B : LanguageFamily A) : Prop where
  sound : ∀ n D, D ∈ s n → D.lang ∈ B
  full : ∀ U ∈ B, ∃ n, ∃ D ∈ s n, D.lang=U

def layer (s : Stream A) (b : Bool) (op : List (Machine A) → List (Machine A)) : Stream A :=
  Nat.rec [constant b] fun n prev => prev ++ (s n ++ op prev)

theorem layer_succ (s : Stream A) (b : Bool) (op : List (Machine A) → List (Machine A)) (n : ℕ) :
    layer s b op (n+1) = let prev := layer s b op n; prev ++ (s n ++ op prev) := rfl

variable {s : Stream A} {B : LanguageFamily A}

def appears (s : Stream A) (U : Set (List A)) := ∃ n, ∃ D ∈ s n, D.lang=U

theorem grows {b op n m} (le : n ≤ m) :
    layer s b op n ⊆ layer s b op m := by
  induction le with
  | refl => exact List.Subset.refl _
  | step _ ih =>
    intro D h
    rw [layer_succ]
    exact List.mem_append.mpr (Or.inl (ih h))

theorem from_base (h : Enumerates s B) (b op) {U} (hu : U ∈ B) :
    appears (layer s b op) U := by
  obtain ⟨n,d,hd,e⟩ := h.full _ hu
  exact ⟨n+1,d,by rw [layer_succ]; exact List.mem_append.mpr (Or.inr
    (List.mem_append.mpr (Or.inl hd))),e⟩

theorem from_operation {b op U V W}
    (hu : appears (layer s b op) U) (hv : appears (layer s b op) V)
    (h : ∀ (l : List (Machine A)) D E, D ∈ l → E ∈ l → D.lang=U → E.lang=V →
      ∃ F ∈ op l, F.lang=W) : appears (layer s b op) W := by
  obtain ⟨n,D,hd,e⟩ := hu
  obtain ⟨m,E,he,f⟩ := hv
  obtain ⟨F,hf,k⟩ := h (layer s b op (max n m)) D E (grows (le_max_left _ _) hd)
    (grows (le_max_right _ _) he) e f
  exact ⟨max n m + 1,F,by rw [layer_succ]; exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr hf))),k⟩

theorem layer_sound {b op} (h : Enumerates s B) {C : LanguageFamily A} (base : B ⊆ C)
    (start : (constant b).lang ∈ C)
    (step : ∀ l : List (Machine A), (∀ D ∈ l, D.lang ∈ C) → ∀ E ∈ op l, E.lang ∈ C)
    (n) : ∀ D ∈ layer s b op n, D.lang ∈ C := by
  induction n with
  | zero =>
    intro D hd
    obtain rfl := List.mem_singleton.mp hd
    exact start
  | succ n ih =>
    intro D hd
    rw [layer_succ] at hd
    rcases List.mem_append.mp hd with hd|hd
    · exact ih D hd
    rcases List.mem_append.mp hd with hd|hd
    · exact base (h.sound _ _ hd)
    exact step _ ih D hd

def boolOps (l : List (Machine A)) :=
  l.map neg ++ l.flatMap fun D => l.map D.meet

theorem bool_enum (h : Enumerates s B) :
    Enumerates (layer s true boolOps) {U | Algebra B U} := by
  constructor
  · apply layer_sound h (fun _ => Algebra.base) (by rw [universal]; exact Algebra.top)
    intro l ih E he
    rcases List.mem_append.mp he with e|e
    · obtain ⟨D,hd,rfl⟩ := List.mem_map.mp e
      rw [neg_lang]
      exact Algebra.compl (ih _ hd)
    obtain ⟨D,hd,he⟩ := List.mem_flatMap.mp e
    obtain ⟨F,hf,rfl⟩ := List.mem_map.mp he
    rw [meet_lang]
    exact Algebra.inter (ih _ hd) (ih _ hf)
  intro U hu
  change Algebra B U at hu
  change appears _ U
  induction hu with
  | top => exact ⟨0,_,List.mem_singleton_self _,universal⟩
  | base k => exact from_base h _ _ k
  | inter _ _ u v =>
    apply from_operation u v
    rintro l D E hd he rfl rfl
    exact ⟨_,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨D,hd,List.mem_map.mpr ⟨E,he,rfl⟩⟩)),meet_lang D E⟩
  | compl _ u =>
    apply from_operation u u
    rintro l D E hd _ rfl _
    exact ⟨_,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨D,hd,rfl⟩)),neg_lang D⟩

variable [DecidableEq A] (letters : List A)
def polOps (l : List (Machine A)) :=
  l.flatMap fun D => l.flatMap fun E => D.join E :: letters.map (D.bridge E)

theorem pol_enum (all : ∀ a, a ∈ letters) (h : Enumerates s B) :
    Enumerates (layer s false (polOps letters)) {U | Polynomial B U} := by
  constructor
  · apply layer_sound h (fun _ => Polynomial.base) (by rw [nothing]; exact Polynomial.empty)
    intro l ih E he
    obtain ⟨D,hd,he⟩ := List.mem_flatMap.mp he
    obtain ⟨F,hf,hk⟩ := List.mem_flatMap.mp he
    rcases List.mem_cons.mp hk with rfl|e
    · rw [join_lang]
      exact Polynomial.union (ih _ hd) (ih _ hf)
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp e
    rw [bridge_lang]
    exact Polynomial.mark _ (ih _ hd) (ih _ hf)
  intro U hu
  change Polynomial B U at hu
  change appears _ U
  induction hu with
  | empty => exact ⟨0,_,List.mem_singleton_self _,nothing⟩
  | base k => exact from_base h _ _ k
  | union _ _ u v =>
    apply from_operation u v
    rintro l D E hd he rfl rfl
    exact ⟨_,List.mem_flatMap.mpr ⟨D,hd,List.mem_flatMap.mpr
      ⟨E,he,List.mem_cons_self⟩⟩,join_lang D E⟩
  | mark i _ _ u v =>
    apply from_operation u v
    rintro l D E hd he rfl rfl
    exact ⟨_,List.mem_flatMap.mpr ⟨D,hd,List.mem_flatMap.mpr ⟨E,he,
      List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i,all i,rfl⟩)⟩⟩,bridge_lang D E i⟩

def pool : ℕ → Stream A
  | 0 => fun _ => [constant false,constant true]
  | k+1 => layer (layer (pool k) false (polOps letters)) true boolOps

theorem pool_enum (all : ∀ a, a ∈ letters) (k : ℕ) :
    Enumerates (pool letters k) (straubing A k) := by
  induction k with
  | zero =>
    rw [pool]; simp only [straubing_zero]
    constructor
    · intro n D hd
      simp at hd
      rcases hd with rfl|rfl
      · exact Or.inl nothing
      exact Or.inr universal
    rintro U (rfl|rfl)
    · exact ⟨0,_,List.mem_cons_self,nothing⟩
    exact ⟨0,_,List.mem_cons_of_mem _ List.mem_cons_self,universal⟩
  | succ k ih => exact bool_enum (pol_enum letters all ih)

theorem pool_mono (k) {n m} (h : n ≤ m) : pool letters k n ⊆ pool letters k m := by
  cases k with
  | zero => exact List.Subset.refl _
  | succ k => exact grows h

end Machine
end Free
end Covering
