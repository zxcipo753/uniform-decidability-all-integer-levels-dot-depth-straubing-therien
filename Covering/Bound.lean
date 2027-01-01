module

public import Covering.Saturation
public import Covering.Rank

@[expose] public section
open Set
namespace Covering
variable {M A X : Type} [Monoid M]

inductive Derive (atoms : Set M) (alph : M → Set A) (G : Frame X (Color M)) (K : ℕ)
    (T : Color M → Lower M → Prop) :
    Color M → Lower M → Prop
  | atom {a L m} (hm : m ∈ atoms) (h : atomColor m a) (hv : valid K L)
      (hc : allColors L (atomColor m)) : Derive atoms alph G K T a L
  | mul {a b c L N} (hb : T b L) (hc : T c N)
      (he : Color.product a b c) : Derive atoms alph G K T a (timesLower L N)
  | relax {a b L N} (h : T a L)
      (hb : b.label=a.label) (hl : a.level ≤ b.level) (he : b.upper ≤ a.upper)
      (hn : valid K N) (hs : N ⊆ L) : Derive atoms alph G K T b N
  | lower {a L Z} (h : T a L)
      (hm : a.label*a.label=a.label) (he : a.upper*a.upper=a.upper) (hl : timesLower L L=L)
      (hv : valid K Z) (hf : ∀ t ∈ Z, ∃ s, maps G s t)
      (ha : allColors Z (fun b => alph b.label=alph a.label)) :
      Derive atoms alph G K T a (timesLower (timesLower L Z) L)
  | upper {a L Z} (h : T a L)
      (hm : a.label*a.label=a.label) (he : a.upper*a.upper=a.upper) (hl : timesLower L L=L)
      (hj : joint G a L Z) (hs : a.level.val+1 < H M + 1) :
      Derive atoms alph G K T ⟨a.label,a.upper*Z*a.upper,⟨a.level.val+1,hs⟩⟩ L


variable (atoms : Set M) (alph : M → Set A) (G : Frame X (Color M)) (K : ℕ)

def closureStage : ℕ → Color M → Lower M → Prop
  | 0, _, _ => False
  | n+1, a, L => closureStage n a L ∨ Derive atoms alph G K (closureStage n) a L

local notation "R" => closureStage atoms alph G K
local notation "T" => Table atoms alph G K

theorem stage_sound (n) {a L} (h : R n a L) : T a L := by
  induction n generalizing a L with
  | zero => rw [closureStage] at h; contradiction
  | succ n ih =>
    rw [closureStage] at h
    rcases h with h|h
    · exact ih h
    cases h with
    | atom i j k l => exact .atom i j k l
    | mul b c d => exact .mul (ih b) (ih c) d
    | relax b c d e f g => exact .relax (ih b) c d e f g
    | lower b c d e f g i => exact .lower (ih b) c d e f g i
    | upper b c d e f g => exact .upper (ih b) c d e f g

theorem stage_complete (n)
    (stop : ∀ a L, R (n+1) a L → R n a L) {a L} (h : T a L) : R n a L := by
  induction h with
  | atom i j k l => apply stop; rw [closureStage]; exact Or.inr (.atom i j k l)
  | mul _ _ d b c => apply stop; rw [closureStage]; exact Or.inr (.mul b c d)
  | relax _ c d e f g b => apply stop; rw [closureStage]; exact Or.inr (.relax b c d e f g)
  | lower _ c d e f g i b => apply stop; rw [closureStage]; exact Or.inr (.lower b c d e f g i)
  | upper _ c d e f g b => apply stop; rw [closureStage]; exact Or.inr (.upper b c d e f g)

abbrev RecordSpace (M : Type) (K : ℕ) := Color M × {L : Lower M // valid K L}

theorem saturation_bound [Finite M] :
    ∀ a L, T a L ↔ R (Nat.card (RecordSpace M K)) a L := by
  let _ : Finite {L : Lower M // valid K L} := finite_lower K
  let B := Nat.card (RecordSpace M K)
  let F (n : ℕ) := {p : RecordSpace M K | R n p.1 p.2.val}
  have raise (n a L) (h : R n a L) : R (n+1) a L := by
    rw [closureStage]
    exact Or.inl h
  have stop : ∃ n ≤ B, ∀ a L, R (n+1) a L → R n a L := by
    by_contra hn
    have grow (n : ℕ) (h : n ≤ B) : (F n).ncard < (F (n+1)).ncard := by
      refine ncard_lt_ncard ?_ (Set.toFinite _)
      refine ⟨fun p => raise n p.1 p.2.val,?_⟩
      intro e
      apply hn
      refine ⟨n,h,fun a L hl => ?_⟩
      exact e (a := (a,⟨L,table_valid (stage_sound atoms alph G K (n+1) hl)⟩)) hl
    have ge (n) (h : n ≤ B+1) : n ≤ (F n).ncard := by
      induction n with
      | zero => omega
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (grow n (by omega)))
    have top : (F (B+1)).ncard ≤ B := by
      simpa [B] using ncard_le_ncard (subset_univ (F (B+1)))
    exact Nat.not_succ_le_self B ((ge _ le_rfl).trans top)
  obtain ⟨n,hn,h⟩ := stop
  refine fun a L => ⟨fun ht => ?_,stage_sound atoms alph G K _⟩
  have k := stage_complete atoms alph G K _ h ht
  change R B a L
  have mono (m) (hm : n ≤ m) : R m a L := by
    induction hm with
    | refl => exact k
    | step _ ih => exact raise _ _ _ ih
  exact mono B hn

end Covering
