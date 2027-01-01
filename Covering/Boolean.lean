module

public import Covering.Tests
public import Mathlib.Data.Fintype.Option

@[expose] public section
open Set
namespace Covering
variable {W A M J : Type} [TopologicalSpace W]

namespace Tests
variable (T : Tests W)

inductive Boolean : Set W → Prop where
  | top : Boolean univ
  | test {U} : U ∈ T.sets → Boolean U
  | inter {U V} : Boolean U → Boolean V → Boolean (U ∩ V)
  | compl {U} : Boolean U → Boolean Uᶜ

theorem bool_clopen {U : Set W} (h : T.Boolean U) : IsClopen U := by
  induction h with
  | top => exact isClopen_univ
  | test h => exact T.clopen _ h
  | inter _ _ a b => exact a.inter b
  | compl _ a => exact a.compl

theorem bool_same {U : Set W} (h : T.Boolean U) {x y : W} (e : T.compare.Same x y) :
    x ∈ U ↔ y ∈ U := by
  induction h with
  | top => exact Iff.rfl
  | test h => exact (T.same_iff x y).mp e _ h
  | inter _ _ a b => exact and_congr a b
  | compl _ a => exact not_congr a

theorem bool_meet {I : Type} (f : I → Set W) (h : ∀ i, T.Boolean (f i)) (s : Finset I) :
    T.Boolean (⋂ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Boolean.top (T := T))
  | @insert i s _ ih =>
    rw [Finset.set_biInter_insert]
    exact .inter (h i) ih

def Covers (word : List A → W) (K : Set W) (L : J → Set W) :=
  ∃ F : Finset (Set W), (∀ U ∈ F, T.Boolean U ∧ ∃ j, ∀ w, word w ∈ U → word w ∉ L j) ∧
    ∀ w, word w ∈ K → ∃ U ∈ F, word w ∈ U

def Common (K : Set W) (L : J → Set W) :=
  ∃ x ∈ K, ∀ j, ∃ y ∈ L j, T.compare.Same x y

theorem no_common (word : List A → W) (hd : DenseRange word) (K : Set W) (L : J → Set W)
    (hk : IsOpen K) (hl : ∀ j, IsOpen (L j)) (cover : T.Covers word K L) :
    ¬T.Common K L := by
  obtain ⟨F,hF,hc⟩ := cover
  rintro ⟨x,hx,ht⟩
  have closed : IsClosed (⋃ U ∈ F, U) :=
    isClosed_biUnion_finset fun _ hu => (T.bool_clopen (hF _ hu).1).isClosed
  have mem : x ∈ ⋃ U ∈ F, U := by
    by_contra hn
    obtain ⟨w,hw,hno⟩ := hd.exists_mem_open (hk.inter closed.isOpen_compl) ⟨x,hx,hn⟩
    obtain ⟨V,hV,hv⟩ := hc w hw
    exact hno (mem_iUnion₂.mpr ⟨V,hV,hv⟩)
  obtain ⟨U,hu,hxu⟩ := mem_iUnion₂.mp mem
  obtain ⟨hb,j,hj⟩ := hF U hu
  obtain ⟨y,hy,he⟩ := ht j
  obtain ⟨w,hw,hw'⟩ := hd.exists_mem_open ((T.bool_clopen hb).isOpen.inter (hl j))
    ⟨y,(T.bool_same hb he).mp hxu,hy⟩
  exact hj w hw hw'

variable [CompactSpace W]

theorem separate_class {L : Set W} (hl : IsClosed L) {x : W}
    (h : ¬∃ y ∈ L, T.compare.Same x y) :
    ∃ U, T.Boolean U ∧ x ∈ U ∧ Disjoint L U := by
  classical
  let f (i : T.sets) : Set W := {y | x ∈ i.val ↔ y ∈ i.val}
  have hb (i : T.sets) : T.Boolean (f i) := by
    by_cases hx : x ∈ i.val
    · rw [show f i = i.val by ext; simp [f,hx]]
      exact .test i.property
    rw [show f i = i.valᶜ by ext; simp [f,hx]]
    exact .compl (.test i.property)
  have hd : Disjoint L (⋂ i, f i) := by
    apply disjoint_left.mpr
    intro y hy he
    exact h ⟨y,hy,(T.same_iff x y).mpr fun U hu => mem_iInter.mp he ⟨U,hu⟩⟩
  obtain ⟨s,hs⟩ := hl.isCompact.elim_finite_subfamily_closed f
    (fun i => (T.bool_clopen (hb i)).isClosed) hd
  exact ⟨_,T.bool_meet f hb s,mem_iInter₂.mpr fun _ _ => Iff.rfl,hs⟩

theorem covering_iff (word : List A → W) (hd : DenseRange word) (K : Set W) (L : J → Set W)
    (hk : IsClopen K) (hl : ∀ j, IsClopen (L j)) :
    T.Covers word K L ↔ ¬T.Common K L := by
  classical
  refine ⟨T.no_common word hd K L hk.isOpen (fun j => (hl j).isOpen),?_⟩
  intro hn
  have cell (x : K) : ∃ U, T.Boolean U ∧ x.val ∈ U ∧ ∃ j, Disjoint (L j) U := by
    have h : ¬∀ j, ∃ y ∈ L j, T.compare.Same x.val y := fun k => hn ⟨x,x.property,k⟩
    obtain ⟨j,hj⟩ := not_forall.mp h
    obtain ⟨U,hU,hx,d⟩ := T.separate_class (hl j).isClosed hj
    exact ⟨U,hU,hx,j,d⟩
  choose U hb hu hdj using cell
  obtain ⟨s,hs⟩ := hk.isClosed.isCompact.elim_finite_subcover U
    (fun x => (T.bool_clopen (hb x)).isOpen) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hu ⟨x,hx⟩⟩)
  refine ⟨s.image U,?_,?_⟩
  · intro V hV
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hV
    obtain ⟨j,hj⟩ := hdj x
    exact ⟨hb x,j,fun _ hw => disjoint_left.mp hj.symm hw⟩
  intro w hw
  obtain ⟨i,hi,he⟩ := mem_iUnion₂.mp (hs hw)
  exact ⟨_,Finset.mem_image_of_mem U hi,he⟩

omit [CompactSpace W] in
theorem common_labels (μ : W → M) (acc : Option J → Set M) :
    T.Common (μ ⁻¹' acc none) (fun j => μ ⁻¹' acc (some j)) ↔
      ∃ f : Option J → M, (∀ i, f i ∈ acc i) ∧ Pointlike T.compare μ (range f) := by
  constructor
  · rintro ⟨x,hx,h⟩
    choose y hy he using h
    let f : Option J → M := fun i => i.elim (μ x) (fun j => μ (y j))
    refine ⟨f,?_,x,?_⟩
    · rintro (_|j)
      · exact hx
      exact hy j
    rintro _ ⟨(_|j),rfl⟩
    · exact ⟨x,rfl,T.compare.same_refl _⟩
    exact ⟨y j,rfl,he j⟩
  rintro ⟨f,hf,u,hu⟩
  obtain ⟨x,hx,hux⟩ := hu (f none) ⟨none,rfl⟩
  refine ⟨x,show μ x ∈ acc none by rw [hx]; exact hf none,?_⟩
  intro j
  obtain ⟨y,hy,huy⟩ := hu _ ⟨some j,rfl⟩
  exact ⟨y,show μ y ∈ acc (some j) by rw [hy]; exact hf _,T.compare.same_trans
    ⟨hux.2,hux.1⟩ huy⟩

variable [Fintype M] [DecidableEq M] [Fintype J] [DecidableEq J]

def coverCheck (acc : Option J → M → Bool) (point : Finset M → Bool) : Bool :=
  decide (¬∃ f : Option J → M, (∀ i, acc i (f i) = true) ∧
    point (Finset.univ.image f) = true)

theorem coverCheck_spec (word : List A → W) (hd : DenseRange word)
    (μ : W → M) (acc : Option J → M → Bool) (point : Finset M → Bool)
    (hc : ∀ i, IsClopen (μ ⁻¹' {m | acc i m = true}))
    (hp : ∀ s, s.Nonempty → (point s = true ↔ Pointlike T.compare μ (s : Set M))) :
    coverCheck acc point = true ↔
    T.Covers word (μ ⁻¹' {m | acc none m = true}) (fun j => μ ⁻¹' {m | acc (some j) m = true}) := by
  rw [T.covering_iff word hd _ _ (hc none) (fun j => hc (some j)),T.common_labels μ (fun i => {m | acc i m = true}),coverCheck,decide_eq_true_eq]
  apply not_congr
  apply exists_congr
  intro f
  rw [hp _ ⟨f none,Finset.mem_image_of_mem f (Finset.mem_univ _)⟩]
  simp

end Tests
end Covering
