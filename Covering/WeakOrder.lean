module

public import Covering.Weak

@[expose] public section
open Set
namespace Covering
namespace Weak

variable {C : Type} {r : C → C → Prop} [IsPreorder C r]

instance : IsPreorder (Tree C) (Weak r) where
  refl t := Weak.refl (fun _ => refl_of r _) t
  trans _ _ _ := compose (r := r) (s := r) (p := r) (fun h k => trans_of r h k)

theorem member {s t : Tree C} (h : s ∈ t.kids) : Weak r s t := by
  cases t
  exact .skip h (refl_of (Weak r) s)

omit [IsPreorder C r] in
theorem list_hits {l k : List (Tree C)} (h : List.SublistForall₂ (Weak r) l k) :
    ∀ t ∈ l, ∃ u ∈ k, Weak r t u := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro t ht
    rcases List.mem_cons.mp ht with e|m
    · subst t; exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨u,hu,k⟩ := ih t m
    exact ⟨u,List.mem_cons_of_mem _ hu,k⟩
  | cons_right _ ih =>
    intro t ht
    obtain ⟨u,hu,k⟩ := ih t ht
    exact ⟨u,List.mem_cons_of_mem _ hu,k⟩

omit [IsPreorder C r] in
theorem join {s t : Tree C} (he : r s.root t.root)
    (hl : List.SublistForall₂ (Weak r) s.kids t.kids) : Weak r s t := by
  cases s
  cases t
  apply hit he
  intro u hu
  obtain ⟨v,hv,h⟩ := list_hits hl u hu
  exact .skip hv h

open Set.PartiallyWellOrderedOn

theorem children_pwo (f : ℕ → Tree C) (bad : IsBadSeq (Weak r) univ f)
    (minimal : ∀ n, IsMinBadSeq (Weak r) sizeOf univ n f) :
    {s | ∃ n, s ∈ (f n).kids}.PartiallyWellOrderedOn (Weak r) := by
  classical
  rw [iff_forall_not_isBadSeq]
  intro g hg
  choose p hp using (show ∀ i, ∃ n, g i ∈ (f n).kids from hg.1)
  have exists_value : ∃ m, ∃ j, p j = m := ⟨p 0,0,rfl⟩
  obtain ⟨n,hn'⟩ := Nat.find_spec exists_value
  have hn (i : ℕ) : p n ≤ p i := hn' ▸ Nat.find_min' exists_value ⟨i,rfl⟩
  let k := p n
  let z (i : ℕ) := if i < k then f i else g (n+(i-k))
  apply minimal k z (fun i hi => (ite_eq_left hi).symm)
  · simpa [z,k] using Tree.kids_smaller (hp n)
  refine ⟨fun _ => mem_univ _,?_⟩
  intro i j hij h
  unfold z at h
  split at h <;> rename_i hi
  · split at h <;> rename_i hj
    · exact bad.2 i j hij h
    let a := n+(j-k)
    have lt : i < p a := lt_of_lt_of_le hi (hn a)
    exact bad.2 i (p a) lt (trans_of (Weak r) h (member (hp a)))
  split at h
  · omega
  exact hg.2 (n+(i-k)) (n+(j-k)) (by omega) h

theorem tree_wqo (q : WellQuasiOrdered r) : WellQuasiOrdered (Weak r) := by
  rw [← partiallyWellOrderedOn_univ_iff,iff_not_exists_isMinBadSeq sizeOf]
  rintro ⟨f,bad,hm⟩
  have h := (children_pwo f bad hm).partiallyWellOrderedOn_sublistForall₂ (Weak r)
  obtain ⟨g,hg⟩ := q.exists_monotone_subseq (fun i => (f i).root)
  obtain ⟨i,j,hij,hl⟩ := h.exists_lt (f := fun i => (f (g i)).kids)
    fun i _ hx => ⟨g i,hx⟩
  exact bad.2 _ _ (g.strictMono hij) (join (hg _ _ hij.le) hl)

end Weak

theorem finite_obstructions {C : Type} {r : C → C → Prop} (wqo : WellQuasiOrdered r)
    (S : Set C) :
    ∃ B : Set C, B.Finite ∧ B ⊆ S ∧ ∀ t ∈ S, ∃ s ∈ B, r s t := by
  classical
  by_contra! hn
  let I := {B : Set C // B.Finite ∧ B ⊆ S}
  choose next hnext hbad using fun i : I => hn i.val i.property.1 i.property.2
  let seq : ℕ → I := Nat.rec ⟨∅,finite_empty,empty_subset _⟩ fun _ i =>
    ⟨insert (next i) i.val,i.property.1.insert _,insert_subset (hnext i) i.property.2⟩
  have mem {i j : ℕ} (h : i < j) : next (seq i) ∈ (seq j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      change next (seq i) ∈ insert (next (seq j)) (seq j).val
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|k
      · exact mem_insert _ _
      exact mem_insert_of_mem _ (ih k)
  obtain ⟨i,j,hij,h⟩ := wqo (fun n => next (seq n))
  exact hbad (seq j) _ (mem hij) h

end Covering
