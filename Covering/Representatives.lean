module

public import Covering.Unfold

@[expose] public section
open Set Topology
namespace Covering
namespace Representatives

variable {X : Type} [PartialOrder X]

def original (X : Type) [PartialOrder X] : Frame X X :=
  preorderFrame X X Eq

def replacement (O : X → Set X) (F : Set X) : Frame X X :=
  preorderFrame X X fun y x => y ∈ F ∧ x ∈ O y

variable [TopologicalSpace X] (O : X → Set X)

def works (p : X) (F V : Set X) :=
  F.Finite ∧ F ⊆ Ici p ∧ IsOpen V ∧ p ∈ V ∧
  ∀ x ∈ V, ∀ t, (original X).above x t → (replacement O F).above p t

def good (p : X) := ∃ F V, works O p F V

theorem inherits {p q : X} {F V} (h : works O p F V) (hq : q ∈ V) (le : q ≤ p) :
    good O q :=
  ⟨F,V,h.1,fun _ hy => le.trans (h.2.1 hy),h.2.2.1,hq,
    fun x hx t ht => (replacement O F).down le (h.2.2.2.2 x hx t ht)⟩

variable [CompactSpace X] (cl : IsClosed {z : X × X | z.1 ≤ z.2})
include cl

theorem maximal_bad (bad : ∃ x, ¬good O x) :
    ∃ p, ¬good O p ∧ ∀ q, p < q → good O q := by
  let B := {x | ¬good O x}
  let : Nonempty B := (show B.Nonempty from bad).to_subtype
  have bounded (c : Set B) (hc : IsChain (· ≤ ·) c) (ne : c.Nonempty) :
      ∃ u : B, ∀ i ∈ c, i ≤ u := by
    let : Nonempty c := ne.to_subtype
    let S := Subtype.val '' c
    let U (i : c) := closure S ∩ Ici i.val.val
    have closed (i : c) : IsClosed (U i) :=
      isClosed_closure.inter (cl.preimage (continuous_const.prodMk continuous_id))
    have sub {i j : c} (h : i.val ≤ j.val) : U i ⊇ U j :=
      fun _ hx => ⟨hx.1,le_trans (show i.val.val ≤ j.val.val from h) hx.2⟩
    have directed : Directed (· ⊇ ·) U := by
      intro i j
      by_cases e : i.val = j.val
      · obtain rfl := Subtype.ext e
        exact ⟨i,Subset.rfl,Subset.rfl⟩
      rcases hc i.property j.property e with h|h
      · exact ⟨j,sub h,Subset.rfl⟩
      exact ⟨i,Subset.rfl,sub h⟩
    obtain ⟨u,hu⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed U directed
      (fun i => ⟨i.val.val,subset_closure ⟨_,i.property,rfl⟩,le_rfl⟩)
      (fun i => (closed i).isCompact) closed
    have ub (i : B) (hi : i ∈ c) : i.val ≤ u := (mem_iInter.mp hu ⟨i,hi⟩).2
    have hbad : u ∈ B := by
      rintro ⟨F,V,h⟩
      obtain ⟨_,hv,i,hi,rfl⟩ := mem_closure_iff.mp
        (mem_iInter.mp hu (Classical.arbitrary c)).1 V h.2.2.1 h.2.2.2.1
      exact i.property (inherits O h hv (ub i hi))
    exact ⟨⟨u,hbad⟩,ub⟩
  obtain ⟨p,hp⟩ := exists_maximal_of_nonempty_chains_bounded bounded le_trans
  exact ⟨p.val,p.property,fun q h => Classical.byContradiction fun hn =>
    h.not_ge (hp ⟨q,hn⟩ h.le)⟩

variable [T2Space X]

theorem compact_representatives (hn : ∀ x, O x ∈ 𝓝 x) (p : X) :
    ∃ F V, works O p F V := by
  classical
  by_contra no
  obtain ⟨b,hb,above⟩ := maximal_bad O cl ⟨p,no⟩
  apply hb
  let I := {q : X // b < q}
  choose F V h using fun q : I => above q.val q.property
  let U := interior (O b)
  have bu : b ∈ U := mem_interior_iff_mem_nhds.mpr (hn b)
  have cup : IsClosed (Ici b) := cl.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨s,hs⟩ := (cup.inter isOpen_interior.isClosed_compl : IsClosed (Ici b ∩ Uᶜ)).isCompact.elim_finite_subcover
    V (fun i => (h i).2.2.1) (by
      rintro x ⟨hx,nx⟩
      have lt : b < x := lt_of_le_of_ne hx (by rintro rfl; exact nx bu)
      exact mem_iUnion.mpr ⟨⟨x,lt⟩,(h ⟨x,lt⟩).2.2.2.1⟩)
  let G := insert b (⋃ i ∈ s, F i)
  let A := U ∪ ⋃ i ∈ s, V i
  have op : IsOpen A := isOpen_interior.union (isOpen_biUnion fun i _ => (h i).2.2.1)
  let Z := {x | ∃ y, x ≤ y ∧ y ∉ A}
  have closed : IsClosed Z := closed_some (cl.inter (op.isClosed_compl.preimage continuous_snd))
  have inc : G ⊆ Ici b := by
    refine insert_subset le_rfl ?_
    intro y hy
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hy
    exact i.property.le.trans ((h i).2.1 hi)
  refine ⟨G,Zᶜ,(s.finite_toSet.biUnion (fun i _ => (h i).1)).insert _,inc,
    closed.isOpen_compl,?_,?_⟩
  · rintro ⟨y,hy,ny⟩
    exact ny (or_iff_not_imp_left.mpr fun k => hs ⟨hy,k⟩)
  intro x hx t
  suffices ∀ z : X, x ≤ z → (original X).above z t → (replacement O G).above b t from
    this x le_rfl
  apply Tree.pieces_induction (P := fun u => ∀ z : X, x ≤ z →
    (original X).above z u → (replacement O G).above b u) t
  intro a l _ ih z hz ht
  rw [Frame.above] at ht
  obtain ⟨y,hy,ha,hk⟩ := ht
  change y = a at ha
  subst a
  have xy : x ≤ y := hz.trans hy
  have mem : y ∈ A := Classical.byContradiction fun n => hx ⟨y,xy,n⟩
  rcases mem with inside|outside
  · rw [Frame.above]
    exact ⟨b,le_rfl,⟨mem_insert _ _,interior_subset inside⟩,fun u hu => ih u hu y xy (hk u hu)⟩
  obtain ⟨i,hi,hv⟩ := mem_iUnion₂.mp outside
  have sub : F i ⊆ G := fun _ m => mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨i,hi,m⟩)
  have hit := (h i).2.2.2.2 y hv (.node y l) (by
    rw [Frame.above]; exact ⟨y,le_rfl,rfl,hk⟩)
  exact (replacement O G).down i.property.le
    ((replacement O (F i)).map_above (replacement O G) id (fun h => h)
      (fun a => ⟨sub a.1,a.2⟩) i.val _ hit)

end Representatives
end Covering
