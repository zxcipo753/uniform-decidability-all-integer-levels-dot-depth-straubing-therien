module

public import Covering.Machine

@[expose] public section
open Set
namespace Covering
namespace Free
namespace Machine
variable {A : Type} [Fintype A] (D E : Machine A)

def reach : ℕ → Finset D.Q :=
  Nat.rec {D.start} fun _ prev =>
    prev ∪ Finset.univ.filter fun q => ∃ p ∈ prev, ∃ i, D.step p i=q

theorem reach_succ (D : Machine A) (n : ℕ) :
    D.reach (n+1) = let prev := D.reach n; prev ∪ Finset.univ.filter fun q => ∃ p ∈ prev, ∃ i, D.step p i=q := rfl

theorem reach_grows (n : ℕ) : D.reach n ⊆ D.reach (n+1) := by
  rw [reach_succ]
  exact Finset.subset_union_left

theorem reach_sound (n) {q} (h : q ∈ D.reach n) : ∃ w, D.run w=q := by
  induction n generalizing q with
  | zero => exact ⟨[],(Finset.mem_singleton.mp h).symm⟩
  | succ n ih =>
    rw [reach_succ] at h
    rcases Finset.mem_union.mp h with h|h
    · exact ih h
    obtain ⟨_,p,hp,i,rfl⟩ := Finset.mem_filter.mp h
    obtain ⟨w,rfl⟩ := ih hp
    exact ⟨w++[i],snoc _ _ _⟩

theorem reach_complete (w) : D.run w ∈ D.reach (Fintype.card D.Q) := by
  have fixpoint : ∃ n ≤ Fintype.card D.Q, D.reach (n+1) ⊆ D.reach n := by
    by_contra h
    have large (n) (hn : n ≤ Fintype.card D.Q + 1) : n ≤ (D.reach n).card := by
      induction n with
      | zero => omega
      | succ n ih =>
        have ne : ¬D.reach (n+1) ⊆ D.reach n := fun he => h ⟨n,by omega,he⟩
        exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
          (Finset.card_lt_card ⟨D.reach_grows _,ne⟩))
    exact Nat.not_succ_le_self _ ((large _ le_rfl).trans (Finset.card_le_univ _))
  obtain ⟨n,hn,h⟩ := fixpoint
  have grow (n m : ℕ) (le : n ≤ m) : D.reach n ⊆ D.reach m := by
    induction le with
    | refl => exact Finset.Subset.refl _
    | step _ ih => exact ih.trans (D.reach_grows _)
  apply grow _ _ hn
  induction w using List.reverseRecOn with
  | nil => exact grow 0 n (Nat.zero_le _) (Finset.mem_singleton_self _)
  | append_singleton w a ih =>
    apply h
    rw [reach_succ]
    exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,D.run w,ih,a,(snoc _ _ _).symm⟩))

def misses := decide (∀ q ∈ D.reach (Fintype.card D.Q), D.final q ≠ true)

theorem misses_spec : D.misses=true ↔ ∀ w, w ∉ D.lang := by
  rw [misses,decide_eq_true_eq]
  constructor
  · exact fun h w => h _ (D.reach_complete w)
  intro h q hq
  obtain ⟨w,rfl⟩ := D.reach_sound _ hq
  exact h w

def separate := (D.meet E).misses

theorem separate_spec : D.separate E=true ↔ Disjoint D.lang E.lang := by
  rw [separate,misses_spec,meet_lang,Set.disjoint_left]
  exact ⟨fun h _ hx hy => h _ ⟨hx,hy⟩,fun h _ e => h e.1 e.2⟩

def included := D.separate E.neg

theorem included_spec : D.included E=true ↔ D.lang ⊆ E.lang := by
  rw [included,separate_spec,neg_lang,Set.disjoint_left]
  simp [Set.subset_def]

def sum : List (Machine A) → Machine A
  | [] => constant false
  | D::l => D.join (sum l)

omit [Fintype A] in
theorem sum_spec (l : List (Machine A)) (w : List A) :
    w ∈ (sum l).lang ↔ ∃ D ∈ l, w ∈ D.lang := by
  induction l with
  | nil => simp [sum,nothing]
  | cons D l ih => simp [sum,join_lang,ih]

end Machine
end Free
end Covering
