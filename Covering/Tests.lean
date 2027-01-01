module

public import Covering.Cuts
public import Covering.Point

@[expose] public section
open Set
namespace Covering
variable {W A : Type} [TopologicalSpace W]

structure Tests (W : Type) [TopologicalSpace W] where
  sets : Set (Set W)
  clopen : ∀ U ∈ sets, IsClopen U

namespace Tests
variable (T : Tests W)

def compare : Comparison W where
  rel x y := ∀ U ∈ T.sets, x ∈ U → y ∈ U
  refl _ := fun _ _ => id
  trans h k := fun U hu a => k U hu (h U hu a)
  closed :=
    closed_all fun U => closed_all fun h =>
      Eq.mpr
        (congrArg IsClosed
          (Set.ext fun _ => imp_iff_not_or :
            {p : W × W | p.1 ∈ U → p.2 ∈ U} = Prod.fst ⁻¹' Uᶜ ∪ Prod.snd ⁻¹' U))
        (((T.clopen U h).isOpen.isClosed_compl.preimage continuous_fst).union
          ((T.clopen U h).isClosed.preimage continuous_snd))

theorem only {x y : W} (h : {x} ∈ T.sets) (e : T.compare.rel x y) : y = x :=
  e _ h rfl

theorem same_iff (x y : W) :
    T.compare.Same x y ↔ ∀ U ∈ T.sets, x ∈ U ↔ y ∈ U :=
  ⟨fun h U hU => ⟨h.1 U hU,h.2 U hU⟩,fun h => ⟨fun U hu => (h U hu).1,fun U hu => (h U hu).2⟩⟩

variable [Monoid W]
structure Calculus (D : Words A W) : Prop where
  top : univ ∈ T.sets
  inter : ∀ U ∈ T.sets, ∀ V ∈ T.sets, U ∩ V ∈ T.sets
  concat : ∀ U ∈ T.sets, ∀ V ∈ T.sets, setMul U V ∈ T.sets
  left : ∀ l U, U ∈ T.sets → {x | D.word l * x ∈ U} ∈ T.sets
  right : ∀ l U, U ∈ T.sets → {x | x * D.word l ∈ U} ∈ T.sets

variable {T} {D : Words A W} (h : T.Calculus D)
include h

theorem finite_meet {I : Type} (x : W) (f : I → Set W) (a : ∀ i, f i ∈ T.sets)
    (b : ∀ i, x ∈ f i) (s : Finset I) :
    ∃ U ∈ T.sets, x ∈ U ∧ ∀ i ∈ s, U ⊆ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨univ,h.top,mem_univ _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V,hV,hx,hf⟩ := ih
    refine ⟨f i ∩ V,h.inter _ (a i) _ hV,⟨b i,hx⟩,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact inter_subset_left
    exact inter_subset_right.trans (hf j hj)

theorem comparison [CompactSpace W] [T2Space W] [ContinuousMul W] : ProductLaws T.compare := by
  constructor
  · intro a b c d hab hcd
    have ha : T.compare.rel (a*c) (b*c) := D.dense.induction_on
      (p := fun z => T.compare.rel (a*z) (b*z)) c
      (T.compare.closed_rel (continuous_const.mul continuous_id) (continuous_const.mul continuous_id))
      fun l U hu => hab _ (h.right l U hu)
    have hb : T.compare.rel (b*c) (b*d) := D.dense.induction_on
      (p := fun z => T.compare.rel (z*c) (z*d)) b
      (T.compare.closed_rel (continuous_id.mul continuous_const) (continuous_id.mul continuous_const))
      fun l U hu => hcd _ (h.left l U hu)
    exact T.compare.trans ha hb
  intro x y v hv
  let I := {U : Set W // U ∈ T.sets ∧ x ∈ U} × {V : Set W // V ∈ T.sets ∧ y ∈ V}
  let B (i : I) := i.1.val ×ˢ i.2.val
  have hc (i : I) : IsClosed (B i) := (T.clopen _ i.1.property.1).isClosed.prod
    (T.clopen _ i.2.property.1).isClosed
  have hs : IsClosed {z : W × W | z.1*z.2 = v} :=
    isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  obtain ⟨p,hp,hu⟩ := compact_choice hs hc fun s => by
    obtain ⟨U,hU,hx,hf⟩ := finite_meet h x (fun i : I => i.1.val)
      (fun i => i.1.property.1) (fun i => i.1.property.2) s
    obtain ⟨V,hV,hy,hg⟩ := finite_meet h y (fun i : I => i.2.val)
      (fun i => i.2.property.1) (fun i => i.2.property.2) s
    obtain ⟨a,ha,b,hb,e⟩ := hv _ (h.concat _ hU _ hV) ⟨x,hx,y,hy,rfl⟩
    exact ⟨(a,b),e,fun i hi => ⟨hf i hi ha,hg i hi hb⟩⟩
  exact ⟨p.1,p.2,hp,fun U hU hx => (hu (⟨U,hU,hx⟩,⟨univ,h.top,mem_univ _⟩)).1,
    fun V hV hy => (hu (⟨univ,h.top,mem_univ _⟩,⟨V,hV,hy⟩)).2⟩

end Tests

end Covering
