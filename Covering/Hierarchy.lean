module

public import Covering.Traces

@[expose] public section
open Set
namespace Covering
namespace Free
variable {A : Type}

theorem first_occurrence (i : A) {w : List A} (h : i ∈ w) :
    ∃ p q, w=p++i::q ∧ i ∉ p := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    by_cases e : i=b
    · subst b
      exact ⟨[],w,rfl,by simp⟩
    obtain ⟨p,q,rfl,hp⟩ := ih ((List.mem_cons.mp h).resolve_left e)
    exact ⟨b::p,q,rfl,by simp [e,hp]⟩

theorem greedy {i : A} {p : List A} (hp : i ∉ p) (l q : List A) :
    (i::l).Sublist (p++i::q) ↔ l.Sublist q := by
  induction p with
  | nil => exact List.cons_sublist_cons
  | cons b p ih =>
    simp only [List.mem_cons,not_or] at hp
    rw [List.cons_append,List.sublist_cons_iff,ih hp.2]
    simp [hp.1]

namespace Alphabet
variable [Finite A] (a : Alphabet A) {U : Lang A}
include a

theorem letter (i : A) (x : Word A) : x ∈ subseqLang [i] ↔ i ∈ a.alph x := by
  obtain ⟨l,h,e⟩ := dense.exists_mem_open
    ((a.fiber (a.alph x)).isOpen.inter (show IsOpen {y | y ∈ subseqLang [i] ↔ x ∈ subseqLang [i]} by
      have c := (subseq_mem [i]).1
      by_cases h : x ∈ subseqLang [i]
      · simpa [h] using c.isOpen
      simp only [h,iff_false]
      exact c.isClosed.isOpen_compl)) ⟨x,rfl,Iff.rfl⟩
  change a.alph (word l)=a.alph x at h
  change word l ∈ subseqLang [i] ↔ x ∈ subseqLang [i] at e
  rw [← e,← h,a.finite,finite_subseq,List.singleton_sublist]
  exact Iff.rfl

theorem negative_subseq (l : List A) : (subseqLang l)ᶜ ∈ a.P₁.sets := by
  induction l with
  | nil => rw [subseqLang,compl_univ]; exact pol_empty _
  | cons i l ih =>
    let D := (subseqLang [i])ᶜ
    have miss : D ∈ a.P₁.sets := by
      apply pol_gap_mem
      refine ⟨(subseq_mem [i]).1.compl,?_⟩
      intro x y e
      simp only [D,mem_compl_iff,a.letter,e]
      exact id
    have k := pol_union miss (pol_mark i miss ih)
    have eq : (subseqLang (i::l))ᶜ = D ∪ mark D i (subseqLang l)ᶜ := by
      apply clopen_ext (subseq_mem _).1.compl k.1
      intro w
      simp only [D,mem_union,finite_mark,mem_compl_iff,finite_subseq,List.singleton_sublist]
      constructor
      · intro h
        by_cases hi : i ∈ w
        · obtain ⟨p,q,rfl,hp⟩ := first_occurrence i hi
          exact Or.inr ⟨p,q,rfl,hp,fun u => h ((greedy hp l q).mpr u)⟩
        exact Or.inl hi
      rintro (h|⟨p,q,rfl,hp,hq⟩) t
      · exact h (t.mem List.mem_cons_self)
      exact hq ((greedy hp l q).mp t)
    rwa [eq]

theorem st_one {U : Lang A} (h : U ∈ (level A 1).sets) : U ∈ a.P₁.sets := by
  classical
  have top : univ ∈ a.P₁.sets := pol_gap_mem a.gap.top
  have basic : ∀ V ∈ (ST A).sets, V ∈ a.P₁.sets := by
    rintro _ (rfl|rfl)
    · exact pol_empty _
    exact top
  change (pol (ST A)).Boolean U at h
  suffices U ∈ a.P₁.sets ∧ Uᶜ ∈ a.P₁.sets from this.1
  induction h with
  | top => exact ⟨top,by rw [compl_univ]; exact pol_empty _⟩
  | test h =>
    refine ⟨pol_extend basic h,?_⟩
    obtain ⟨f,hf,rfl⟩ := pol_iff_finite_union.mp h
    clear h
    induction f using Finset.induction_on with
    | empty => simpa using top
    | @insert i f _ ih =>
      rw [Finset.set_biUnion_insert,compl_union]
      refine (pol_gap a.gap).inter ?_ (ih fun _ e => hf _ (Finset.mem_insert_of_mem e))
      rcases decompose_ST (hf _ (Finset.mem_insert_self i f)) with rfl|⟨l,rfl⟩
      · rwa [compl_empty]
      exact a.negative_subseq l
  | inter _ _ h k =>
    exact ⟨(pol_gap a.gap).inter h.1 k.1,by rw [compl_inter]; exact pol_union h.2 k.2⟩
  | compl _ h => exact ⟨h.2,by rw [compl_compl]; exact h.1⟩

theorem at_one (h : U ∈ a.AT.sets) : U ∈ (level A 1).sets := by
  classical
  let T := pol (ST A)
  have hx (x : U) : ∃ V, T.Boolean V ∧ x.val ∈ V ∧ Disjoint Uᶜ V := by
    apply T.separate_class h.1.isOpen.isClosed_compl
    rintro ⟨y,hy,e⟩
    apply hy
    apply h.2 _ _ _ x.property
    ext i
    rw [← a.letter,← a.letter]
    exact (T.same_iff _ _).mp e _ (subseq_mem [i])
  choose V hb hv hd using hx
  obtain ⟨s,hs⟩ := h.1.isClosed.isCompact.elim_finite_subcover V
    (fun i => (T.bool_clopen (hb i)).isOpen) fun x u => mem_iUnion.mpr ⟨⟨x,u⟩,hv ⟨x,u⟩⟩
  have eq : U = (⋂ i ∈ s, (V i)ᶜ)ᶜ := by
    rw [compl_iInter]
    simp only [compl_iInter,compl_compl]
    refine Subset.antisymm hs ?_
    intro y hy
    obtain ⟨i,_,k⟩ := mem_iUnion₂.mp hy
    exact Classical.byContradiction fun e => disjoint_left.mp (hd i) e k
  change T.Boolean U
  rw [eq]
  exact .compl (T.bool_meet _ (fun i => .compl (hb i)) s)

theorem pin_straubing : pol (level A 1) = a.P₁ := by
  have eq : (pol (level A 1)).sets = a.P₁.sets :=
    Set.ext fun _ => ⟨pol_extend (fun _ h => a.st_one h),
      pol_extend (fun _ h => pol_gap_mem (a.at_one h))⟩
  exact (show ∀ P Q : Tests (Word A), P.sets=Q.sets → P=Q by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    congr) _ _ eq

theorem level_three : level A 3 = bool a.P₂ := by
  change bool (pol (bool (pol (level A 1)))) = _
  rw [a.pin_straubing]
  rfl

end Alphabet
end Free
end Covering
