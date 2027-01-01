module

public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Order.Zorn
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

@[expose] public section
open Set
namespace Covering

variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V]

theorem closed_all {I : Sort*} {p : I → W → Prop} (h : ∀ i, IsClosed {x | p i x}) :
    IsClosed {x | ∀ i, p i x} := by
  rw [show {x | ∀ i, p i x} = ⋂ i,{x | p i x} by ext; simp]
  exact isClosed_iInter h

theorem closed_some [CompactSpace V] [CompactSpace W] [T2Space W] {p : W → V → Prop}
    (h : IsClosed {z : W × V | p z.1 z.2}) : IsClosed {x | ∃ y, p x y} := by
  convert (h.isCompact.image continuous_fst).isClosed using 1
  ext x
  exact ⟨fun ⟨y,hy⟩ => ⟨(x,y),hy,rfl⟩, fun ⟨⟨_,y⟩,h',rfl⟩ => ⟨y,h'⟩⟩

theorem compact_choice [CompactSpace W] {I : Type} {U : I → Set W} {S : Set W}
    (hc : IsClosed S) (hu : ∀ i, IsClosed (U i))
    (h : ∀ f : Finset I, ∃ x ∈ S, ∀ i ∈ f, x ∈ U i) :
    ∃ x ∈ S, ∀ i, x ∈ U i := by
  obtain ⟨x,hx,hux⟩ := hc.isCompact.inter_iInter_nonempty U hu fun f => by
    obtain ⟨y,hy,hy'⟩ := h f
    exact ⟨y,hy,mem_iInter₂.mpr hy'⟩
  exact ⟨x,hx,mem_iInter.mp hux⟩

structure Comparison (W : Type) [TopologicalSpace W] where
  rel : W → W → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  closed : IsClosed {z : W × W | rel z.1 z.2}

namespace Comparison
variable (R : Comparison W)

def Same (x y : W) := R.rel x y ∧ R.rel y x

theorem same_refl (x : W) : R.Same x x := ⟨R.refl x, R.refl x⟩

theorem same_trans {x y z : W} (a : R.Same x y) (b : R.Same y z) : R.Same x z :=
  ⟨R.trans a.1 b.1,R.trans b.2 a.2⟩

theorem closed_rel {f g : V → W} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | R.rel (f x) (g x)} :=
  R.closed.preimage (hf.prodMk hg)

theorem closed_same {f g : V → W} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | R.Same (f x) (g x)} :=
  (R.closed_rel hf hg).inter (R.closed_rel hg hf)

def pair : Comparison (W × W) where
  rel x y := R.rel x.1 y.1 ∧ R.rel x.2 y.2
  refl _ := ⟨R.refl _, R.refl _⟩
  trans a b := ⟨R.trans a.1 b.1,R.trans a.2 b.2⟩
  closed := (R.closed_rel (continuous_fst.fst) (continuous_snd.fst)).inter
    (R.closed_rel (continuous_fst.snd) (continuous_snd.snd))

theorem maximal [CompactSpace W] {S : Set W} (hs : IsClosed S) (hn : S.Nonempty) :
    ∃ x ∈ S, ∀ y ∈ S, R.rel x y → R.rel y x := by
  let r : S → S → Prop := fun x y => R.rel x y
  let : Nonempty S := hn.to_subtype
  have bounds : ∀ c, IsChain r c → c.Nonempty → ∃ u, ∀ a ∈ c, r a u := by
    intro c hc cn
    let : Nonempty c := cn.to_subtype
    let U (i : c) := S ∩ {x | R.rel i.val.val x}
    have hU (i) : IsClosed (U i) := hs.inter (R.closed_rel continuous_const continuous_id)
    have hm {i j : c} (h : r i.val j.val) : U i ⊇ U j :=
      fun _ hx => ⟨hx.1,R.trans h hx.2⟩
    have hd : Directed (· ⊇ ·) U := by
      intro i j
      by_cases e : i.val = j.val
      · have eq := Subtype.ext e
        subst j
        exact ⟨i,Subset.rfl,Subset.rfl⟩
      rcases hc i.property j.property e with h|h
      · exact ⟨j,hm h,Subset.rfl⟩
      · exact ⟨i,Subset.rfl,hm h⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed U hd
      (fun i => ⟨i.val.val,i.val.property,R.refl _⟩) (fun i => (hU i).isCompact) hU
    exact ⟨⟨x,(mem_iInter.mp hx (Classical.arbitrary c)).1⟩,fun a ha =>
      (mem_iInter.mp hx ⟨a,ha⟩).2⟩
  obtain ⟨x,hx⟩ := exists_maximal_of_nonempty_chains_bounded bounds (fun a b => R.trans a b)
  exact ⟨x,x.property,fun y hy => hx ⟨y,hy⟩⟩

theorem maximal_above [CompactSpace W] {S : Set W} (hs : IsClosed S) {x : W} (hx : x ∈ S) :
    ∃ y ∈ S, R.rel x y ∧ ∀ z ∈ S, R.rel y z → R.rel z y := by
  obtain ⟨y,⟨hy,hxy⟩,hm⟩ := R.maximal
    (hs.inter (R.closed_rel (continuous_const (y := x)) continuous_id)) ⟨x,hx,R.refl _⟩
  exact ⟨y,hy,hxy,fun z hz hyz => hm z ⟨hz,R.trans hxy hyz⟩ hyz⟩

end Comparison

structure ProductLaws [Mul W] (R : Comparison W) : Prop where
  mul : ∀ {a b c d}, R.rel a b → R.rel c d → R.rel (a*c) (b*d)
  lift : ∀ {x y v}, R.rel (x*y) v → ∃ a b, a*b = v ∧ R.rel x a ∧ R.rel y b

namespace ProductLaws

variable [Mul W] {R : Comparison W} (law : ProductLaws R)
include law

theorem mul_same {a b c d} (h : R.Same a b) (k : R.Same c d) : R.Same (a*c) (b*d) :=
  ⟨law.mul h.1 k.1, law.mul h.2 k.2⟩

/-- A maximal cut in the class works for all representatives simultaneously. -/
theorem common_cut [CompactSpace W] [ContinuousMul W] {x y v : W} (h : R.rel (x*y) v) :
    ∃ a b, R.rel x a ∧ R.rel y b ∧ R.Same (a*b) v ∧
      ∀ w, R.Same w v → ∃ l r, l*r = w ∧ R.Same a l ∧ R.Same b r := by
  obtain ⟨l,r,e,hl,hr⟩ := law.lift h
  let S := {p : W × W | R.rel x p.1 ∧ R.rel y p.2 ∧ R.Same (p.1*p.2) v}
  have hc : IsClosed S := (R.closed_rel continuous_const continuous_fst).inter
    ((R.closed_rel continuous_const continuous_snd).inter
    (R.closed_same (continuous_fst.mul continuous_snd) continuous_const))
  obtain ⟨⟨a,b⟩,⟨ha,hb,hv⟩,hm⟩ := R.pair.maximal hc ⟨(l,r),hl,hr,e.symm ▸ R.same_refl v⟩
  refine ⟨a,b,ha,hb,hv,?_⟩
  intro w hw
  obtain ⟨i,j,hij,hi,hj⟩ := law.lift (R.trans hv.1 hw.2)
  have back := hm (i,j) ⟨R.trans ha hi,R.trans hb hj,by change R.Same (i*j) v; rwa [hij]⟩ ⟨hi,hj⟩
  exact ⟨i,j,hij,⟨hi,back.1⟩,hj,back.2⟩

end ProductLaws
end Covering
