module

public import Covering.AllWindows
public import Covering.GridObservation

@[expose] public section
open Set
namespace Covering
namespace Presentation
namespace Projected
open Operation
noncomputable section

variable {C D : Type} [Preorder D]
variable (op : Operation C) (π : C → D) (prod : D → D → D → Prop)
    (law : op.Projection π prod)

/-- A vertex asks for several alternatives at one and the same
position. Each alternative gets its own witnesses. -/
def meets (s : Set (Set D)) (a : Family C) :=
  s.Nonempty ∧ ∀ t ∈ s, demand π t a

def pairSet (s t u : Set D) :=
  s.Nonempty ∧ ∀ i ∈ s, ∃ j ∈ t, ∃ k ∈ u, prod i j k

def alternativesOf (a : Family C) := {s | demand π s a}

theorem self_meets (a : Family C) : meets π (alternativesOf π a) a := by
  obtain ⟨s,hs⟩ := a.property
  refine ⟨⟨π '' s.val,(Finset.coe_nonempty.mpr s.property).image _,s,hs,?_⟩,fun _ h => h⟩
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,hi,le_rfl⟩

include law in
theorem separate_factors {a b : Family C} {s : Set (Set D)} (h : op.usable a b)
    (ok : meets π s (op.combine a b h)) :
    s.Nonempty ∧ ∃ t u, meets π t a ∧ meets π u b ∧
      ∀ i ∈ s, ∃ j ∈ t, ∃ k ∈ u, pairSet prod i j k := by
  refine ⟨ok.1,_,_,self_meets π a,self_meets π b,?_⟩
  intro i hi
  obtain ⟨ne,j,k,hj,hk,p⟩ := op.factors π prod law h (ok.2 i hi)
  exact ⟨j,hj,k,hk,ne,p⟩

include law in
theorem combine_factors {a b : Family C} {s t u : Set (Set D)} (hn : s.Nonempty)
    (ha : meets π t a) (hb : meets π u b)
    (h : ∀ i ∈ s, ∃ j ∈ t, ∃ k ∈ u, pairSet prod i j k) :
    ∃ e : op.usable a b, meets π s (op.combine a b e) := by
  have each (i) (hi : i ∈ s) : ∃ e : op.usable a b, demand π i (op.combine a b e) := by
    obtain ⟨j,hj,k,hk,p⟩ := h i hi
    exact op.join π prod law p.1 (ha.2 _ hj) (hb.2 _ hk) p.2
  obtain ⟨i,hi⟩ := hn
  obtain ⟨e,_⟩ := each i hi
  refine ⟨e,⟨i,hi⟩,?_⟩
  intro j hj
  obtain ⟨_,m⟩ := each j hj
  exact m

variable (P Q : Wood C)
local notation "L" => posFrame P (meets π)
local notation "R" => posFrame Q (meets π)
local notation "T" => op.paired P Q (meets π)

include law in
theorem tensor_split (t : Template (Set D)) (z : op.survivors P Q) (ht : (T).above z t) :
    ∃ u v, Joined (pairSet prod) t u v ∧ (L).above z.val.1 u ∧ (R).above z.val.2 v := by
  classical
  revert z
  apply Tree.pieces_induction (P := fun t => ∀ z : op.survivors P Q, (T).above z t →
    ∃ u v, Joined (pairSet prod) t u v ∧ (L).above z.val.1 u ∧ (R).above z.val.2 v) t
  intro a l _ ih z h
  rw [Frame.above] at h
  obtain ⟨w,hw,ok,kids⟩ := h
  obtain ⟨hn,b,c,hb,hc,p⟩ := separate_factors op π prod law w.property ok
  choose u v info using fun s : {s // s ∈ l} => ih _ s.property w (kids _ s.property)
  let triples : List (Triple (Set D)) := l.attach.map fun s => (s.val,u s,v s)
  have key : triples.map Prod.fst = l := by simp [triples,Function.comp_def]
  have allKids (r : Triple (Set D)) (hr : r ∈ triples) :
      Joined (pairSet prod) r.1 r.2.1 r.2.2 ∧ (L).above w.val.1 r.2.1 ∧ (R).above w.val.2 r.2.2 := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact info s
  have join := Joined.node triples hn p fun r hr => (allKids r hr).1
  rw [key] at join
  refine ⟨_,_,join,?_,?_⟩
  · rw [Frame.above]
    refine ⟨w.val.1,hw.1,hb,?_⟩
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (allKids s hs).2.1
  rw [Frame.above]
  refine ⟨w.val.2,hw.2,hc,?_⟩
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact (allKids s hs).2.2

include law in
theorem tensor_join {t u v : Template (Set D)} (join : Joined (pairSet prod) t u v)
    {x y} (hx : (L).above x u) (hy : (R).above y v) :
    ∃ z : op.survivors P Q, (L).rel x z.val.1 ∧ (R).rel y z.val.2 ∧ (T).above z t := by
  induction join generalizing x y with
  | node l hn h _ ih =>
    rw [Frame.above] at hx hy
    obtain ⟨a,ha,hb,hk⟩ := hx
    obtain ⟨b,hb',hc,hl⟩ := hy
    obtain ⟨e,m⟩ := combine_factors op π prod law hn hb hc h
    let z : op.survivors P Q := ⟨(a,b),e⟩
    refine ⟨z,ha,hb',?_⟩
    rw [Frame.above]
    refine ⟨z,(T).refl _,m,?_⟩
    intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    obtain ⟨w,hw,hv,k⟩ := ih i hi (hk _ (List.mem_map.mpr ⟨_,hi,rfl⟩))
      (hl _ (List.mem_map.mpr ⟨_,hi,rfl⟩))
    exact (T).down (x := z) (y := w) ⟨hw,hv⟩ k

def observe (π : C → D) (K : ℕ) (S : Wood C) : Set (Template (Set D)) :=
  {t | vertices t ≤ K ∧ t ∈ language (meets π) S}

include law in
theorem product_observe (K : ℕ) :
    observe π K (op.tensor P Q) = templateProduct (pairSet prod) (observe π K P) (observe π K Q) := by
  ext t
  constructor
  · rintro ⟨size,mem⟩
    obtain ⟨z,hz⟩ := (op.tensor_test P Q _ t).mp mem
    obtain ⟨u,v,m,hu,hv⟩ := tensor_split op π prod law P Q t z hz
    obtain ⟨e,f⟩ := joined_size m
    exact ⟨u,⟨e ▸ size,(pos_accepts P _ u).mp ⟨_,hu⟩⟩,v,⟨f ▸ size,(pos_accepts Q _ v).mp ⟨_,hv⟩⟩,m⟩
  rintro ⟨u,⟨sz,hu⟩,v,⟨_,hv⟩,m⟩
  obtain ⟨x,hx⟩ := (pos_accepts P _ u).mpr hu
  obtain ⟨y,hy⟩ := (pos_accepts Q _ v).mpr hv
  obtain ⟨z,_,_,hz⟩ := tensor_join op π prod law P Q m hx hy
  exact ⟨(joined_size m).1.trans_le sz,(op.tensor_test P Q _ t).mpr ⟨z,hz⟩⟩

end
end Projected
end Presentation
end Covering
