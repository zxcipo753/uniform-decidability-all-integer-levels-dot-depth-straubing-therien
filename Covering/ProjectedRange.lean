module

public import Covering.ProjectedTests

@[expose] public section
open Set
namespace Covering
namespace Presentation
namespace Projected
open Operation
noncomputable section

variable {C D : Type} [PartialOrder D] (π : C → D)

def proper (s : Set (Set D)) := s.Nonempty ∧ ∀ t ∈ s, t.Nonempty

def compares (s t : Set (Set D)) := proper s ∧
  ∀ a ∈ s, ∃ b ∈ t, ∀ i ∈ a, ∃ j ∈ b, i ≤ j

def closedTests (D : Type) [PartialOrder D] (K : ℕ) : Set (Set (Tests D K)) :=
  {s | (∀ t ∈ s, everywhere proper t.val) ∧
    ∀ t ∈ s, ∀ u : Tests D K, Weak compares u.val t.val → u ∈ s}

theorem wellFormed {a : Template (Set D)} {b : Tree (Family C)}
    (h : Weak (meets π) a b) : everywhere proper a := by
  induction h with
  | hit h _ ih => rw [everywhere_node]; exact ⟨⟨h.1,fun t ht => (h.2 t ht).1⟩,ih⟩
  | skip _ _ ih => exact ih

theorem closed_observe (P : Wood C) (K : ℕ) :
    {t : Tests D K | t.val ∈ observe π K P} ∈ closedTests D K := by
  constructor
  · rintro _ ⟨_,_,_,h⟩
    exact wellFormed π h
  rintro _ ⟨_,t,ht,h⟩ u w
  refine ⟨u.property,t,ht,Weak.compose (p := meets π) ?_ w h⟩
  rintro a b d ⟨⟨ne,n⟩,k⟩ m
  refine ⟨ne,?_⟩
  intro s hs
  obtain ⟨v,hv,e⟩ := k s hs
  obtain ⟨_,f,hf,g⟩ := m.2 v hv
  refine ⟨n s hs,f,hf,?_⟩
  intro i hi
  obtain ⟨j,hj,l⟩ := e i hi
  obtain ⟨x,hx,r⟩ := g j hj
  exact ⟨x,hx,l.trans r⟩

variable [Finite D] (onto : Function.Surjective π)

include onto in
theorem liftFamily (s : Set (Set D)) (ok : proper s) :
    ∃ a : Family C, ∀ b, meets π b a ↔ compares b s := by
  classical
  choose f hf using onto
  let g (t : ↥s) : Bag C :=
    ⟨(toFinite t.val).toFinset.image f,Finset.image_nonempty.mpr
      (by simpa using ok.2 t t.property)⟩
  have : Nonempty ↥s := ok.1.to_subtype
  refine ⟨⟨(finite_range g).toFinset,by simpa using range_nonempty g⟩,?_⟩
  intro b
  constructor
  · intro m
    refine ⟨⟨m.1,fun _ k => (m.2 _ k).1⟩,?_⟩
    intro u hu
    obtain ⟨_,v,hv,h⟩ := m.2 u hu
    obtain ⟨t,rfl⟩ := (finite_range g).mem_toFinset.mp hv
    refine ⟨_,t.property,?_⟩
    intro i hi
    obtain ⟨x,hx,e⟩ := h i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact ⟨j,(toFinite _).mem_toFinset.mp hj,by rwa [hf] at e⟩
  rintro ⟨⟨ne,m⟩,k⟩
  refine ⟨ne,?_⟩
  intro u hu
  obtain ⟨v,hv,l⟩ := k u hu
  refine ⟨m _ hu,_,(finite_range g).mem_toFinset.mpr ⟨⟨v,hv⟩,rfl⟩,?_⟩
  intro i hi
  obtain ⟨j,hj,r⟩ := l i hi
  exact ⟨_,Finset.mem_image.mpr ⟨j,(toFinite _).mem_toFinset.mpr hj,rfl⟩,by rwa [hf]⟩

include onto in
theorem lift_test (t : Template (Set D)) (h : everywhere proper t) :
    ∃ u : Tree (Family C), Weak (meets π) t u ∧
      Weak (fun a s => ∀ b, meets π b a ↔ compares b s) u t := by
  apply Tree.pieces_induction (P := fun t => everywhere proper t →
    ∃ u, Weak (meets π) t u ∧ Weak (fun a s => ∀ b, meets π b a ↔ compares b s) u t) t _ h
  intro s l _ ih m
  rw [everywhere_node] at m
  obtain ⟨a,ha⟩ := liftFamily π onto s m.1
  choose f hf using fun i : {u // u ∈ l} => ih _ i.property (m.2 _ i.property)
  have e : compares s s := ⟨m.1,fun u hu => ⟨u,hu,fun i hi => ⟨i,hi,le_rfl⟩⟩⟩
  refine ⟨.node a (l.attach.map f),.hit ((ha _).mpr e) ?_,.hit ha ?_⟩
  · exact fun v hv => .skip (List.mem_map.mpr ⟨⟨v,hv⟩,List.mem_attach _ _,rfl⟩) (hf ⟨v,hv⟩).1
  intro v hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
  exact .skip i.property (hf i).2

include onto in
theorem realize_tests {K : ℕ} {s : Set (Tests D K)} (h : s ∈ closedTests D K) :
    ∃ P : Wood C, s = {t : Tests D K | t.val ∈ observe π K P} := by
  classical
  choose f hf using fun i : ↥s => lift_test π onto i.val.val (h.1 _ i.property)
  refine ⟨(finite_range f).toFinset,?_⟩
  ext t
  constructor
  · intro ht
    exact ⟨t.property,_,(finite_range f).mem_toFinset.mpr ⟨⟨t,ht⟩,rfl⟩,(hf ⟨t,ht⟩).1⟩
  rintro ⟨_,u,hu,w⟩
  obtain ⟨i,rfl⟩ := (finite_range f).mem_toFinset.mp hu
  exact h.2 _ i.property t (Weak.compose (fun e m => (m _).mp e) w (hf i).2)

end
end Projected
end Presentation
end Covering
