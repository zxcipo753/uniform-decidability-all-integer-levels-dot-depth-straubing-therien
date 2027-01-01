module

public import Covering.Pairing

@[expose] public section
open Set
namespace Covering
namespace Presentation
namespace Operation

variable {C D : Type}
abbrev Wood (C : Type) := Finset (Tree (Family C))

variable (op : Operation C) (P Q : Wood C)

def survivors := {z : ↥(positions P) × ↥(positions Q) //
  op.usable z.1.val.root z.2.val.root}

instance : Finite (op.survivors P Q) := by unfold survivors; infer_instance
noncomputable instance : Fintype (op.survivors P Q) := Fintype.ofFinite _

noncomputable def endpoint (z : op.survivors P Q) : Family C :=
  op.combine z.val.1.val.root z.val.2.val.root z.property

def paired {A : Type} (p : A → Family C → Prop) : Frame (op.survivors P Q) A where
  rel x y := y.val.1.val ∈ x.val.1.val.pieces ∧ y.val.2.val ∈ x.val.2.val.pieces
  refl _ := ⟨piece_self _,piece_self _⟩
  trans h k := ⟨(piece_below h.1).1 k.1,(piece_below h.2).1 k.2⟩
  allows z a := p a (op.endpoint P Q z)

theorem anti {A : Type} (p : A → Family C → Prop) (x y : op.survivors P Q)
    (h : (op.paired P Q p).rel x y) (k : (op.paired P Q p).rel y x) : x=y :=
  Subtype.ext (Prod.ext (pos_anti P p _ _ h.1 k.1) (pos_anti Q p _ _ h.2 k.2))

noncomputable def tensor : Wood C := by
  classical
  let F := op.paired P Q Eq
  exact (finite_range (fun z => Codes.liftTree (op.endpoint P Q)
    (unroll F (Fintype.card (op.survivors P Q)) z))).toFinset

theorem tensor_test {A : Type} (p : A → Family C → Prop) (t : Tree A) :
    t ∈ language p (op.tensor P Q) ↔ (op.paired P Q p).accepts t := by
  classical
  let F := op.paired P Q p
  let g := unroll F (Fintype.card (op.survivors P Q))
  let f := op.endpoint P Q
  let v (x) := Codes.liftTree f (g x)
  have same (n) (x) : unroll (op.paired P Q Eq) n x = unroll F n x := by
    induction n generalizing x with
    | zero => rfl
    | succ n ih =>
      rw [unroll,unroll,funext ih]
      rfl
  have eq : op.tensor P Q = (finite_range v).toFinset := by
    ext u
    simp only [tensor,Set.Finite.mem_toFinset,mem_range,v,g,f,same]
  rw [eq]
  constructor
  · rintro ⟨u,hu,w⟩
    obtain ⟨x,rfl⟩ := (finite_range v).mem_toFinset.mp hu
    exact ⟨x,unpack F p f (fun _ _ => Iff.rfl) x (g x) (unroll_inc F _ (F.refl x)) t w⟩
  rintro ⟨x,h⟩
  have k : Weak (fun a z => F.allows z a) t (g x) :=
    F.unroll_dominates (op.anti P Q p) _ x h _ (Finset.card_le_univ _)
  have m (q : Tree (op.survivors P Q)) : Weak (fun z b => f z=b) q (Codes.liftTree f q) := by
    apply Tree.pieces_induction (P := fun w => Weak (fun z b => f z=b) w (Codes.liftTree f w)) q
    intro y l _ ih
    rw [Codes.liftTree]
    exact .hit rfl fun u hu => .skip (List.mem_map.mpr ⟨u,hu,rfl⟩) (ih u hu)
  refine ⟨_,(finite_range v).mem_toFinset.mpr ⟨x,rfl⟩,?_⟩
  exact Weak.compose (r := fun a z => F.allows z a) (s := fun z b => f z=b) (p := p)
    (fun {a z b} h e => by subst b; exact h) k (m _)

variable [Preorder D] (π : C → D) (prod : D → D → D → Prop)
    (law : op.Projection π prod)

local notation "L" => posFrame P (demand π)
local notation "R" => posFrame Q (demand π)
local notation "T" => op.paired P Q (demand π)

include law in
theorem tensor_split (t : Template D) (z : op.survivors P Q) (ht : (T).above z t) :
    ∃ u v, Joined prod t u v ∧ (L).above z.val.1 u ∧ (R).above z.val.2 v := by
  classical
  revert z
  apply Tree.pieces_induction (P := fun t => ∀ z : op.survivors P Q, (T).above z t →
    ∃ u v, Joined prod t u v ∧ (L).above z.val.1 u ∧ (R).above z.val.2 v) t
  intro a l _ ih z h
  rw [Frame.above] at h
  obtain ⟨w,hw,ok,kids⟩ := h
  obtain ⟨hn,b,c,hb,hc,p⟩ := op.factors π prod law w.property ok
  choose u v info using fun s : {s // s ∈ l} => ih _ s.property w (kids _ s.property)
  let triples : List (Triple D) := l.attach.map fun s => (s.val,u s,v s)
  have key : triples.map Prod.fst = l := by simp [triples,Function.comp_def]
  have allKids (r : Triple D) (hr : r ∈ triples) :
      Joined prod r.1 r.2.1 r.2.2 ∧ (L).above w.val.1 r.2.1 ∧ (R).above w.val.2 r.2.2 := by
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
theorem tensor_join {t u v : Template D} (join : Joined prod t u v)
    {x y} (hx : (L).above x u) (hy : (R).above y v) :
    ∃ z : op.survivors P Q, (L).rel x z.val.1 ∧ (R).rel y z.val.2 ∧ (T).above z t := by
  induction join generalizing x y with
  | node l hn h _ ih =>
    rw [Frame.above] at hx hy
    obtain ⟨a,ha,hb,hk⟩ := hx
    obtain ⟨b,hb',hc,hl⟩ := hy
    obtain ⟨e,m⟩ := op.join π prod law hn hb hc h
    let z : op.survivors P Q := ⟨(a,b),e⟩
    refine ⟨z,ha,hb',?_⟩
    rw [Frame.above]
    refine ⟨z,(T).refl _,m,?_⟩
    intro s hs
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hs
    obtain ⟨w,hw,hv,k⟩ := ih i hi (hk _ (List.mem_map.mpr ⟨_,hi,rfl⟩))
      (hl _ (List.mem_map.mpr ⟨_,hi,rfl⟩))
    exact (T).down (x := z) (y := w) ⟨hw,hv⟩ k

def coordinate (π : C → D) (K : ℕ) (S : Wood C) : Set (Template D) :=
  {t | vertices t ≤ K ∧ t ∈ language (demand π) S}

include law in
theorem product_coordinate (K : ℕ) :
    coordinate π K (op.tensor P Q) = templateProduct prod (coordinate π K P) (coordinate π K Q) := by
  ext t
  constructor
  · rintro ⟨size,mem⟩
    obtain ⟨z,hz⟩ := (op.tensor_test P Q _ t).mp mem
    obtain ⟨u,v,m,hu,hv⟩ := op.tensor_split P Q π prod law t z hz
    obtain ⟨e,f⟩ := joined_size m
    exact ⟨u,⟨e ▸ size,(pos_accepts P _ u).mp ⟨_,hu⟩⟩,v,⟨f ▸ size,(pos_accepts Q _ v).mp ⟨_,hv⟩⟩,m⟩
  rintro ⟨u,⟨sz,hu⟩,v,⟨_,hv⟩,m⟩
  obtain ⟨x,hx⟩ := (pos_accepts P _ u).mpr hu
  obtain ⟨y,hy⟩ := (pos_accepts Q _ v).mpr hv
  obtain ⟨z,_,_,hz⟩ := op.tensor_join P Q π prod law m hx hy
  exact ⟨(joined_size m).1.trans_le sz,(op.tensor_test P Q _ t).mpr ⟨z,hz⟩⟩

end Operation
end Presentation
end Covering
