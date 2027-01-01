module

public import Covering.Coordinates

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {X M D : Type} {r : X → X → Prop} [IsPreorder X r]
    {mul : Lower r → Lower r → Lower r} (v : View r mul)

theorem View.order_list (a b : v.carrier) :
    dominates r (v.liftList a) (v.liftList b) ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨z,eq⟩ := v.onto b
    rw [← eq,← v.adj]
    intro i hi
    obtain ⟨j,hj,k⟩ := h i hi
    exact z.property k ((v.adj b z).mpr eq.ge j hj)
  intro h
  let z : Lower r := ⟨{i | ∃ j ∈ v.liftList b, r i j},by
    rintro a b k ⟨j,hj,m⟩; exact ⟨j,hj,trans_of r k m⟩⟩
  have k : b ≤ v.restrictTo z := (v.adj b z).mp fun i hi => ⟨i,hi,refl_of r _⟩
  exact (v.adj a z).mpr (h.trans k)

theorem View.raw_order (a b : Slice M v.carrier) :
    rawLe r (v.raw a) (v.raw b) ↔ a ≤ b :=
  and_congr_right fun _ => v.order_list _ _

variable [Finite D] (γ : D → Raw M X)

def corresponds (s : Set D) (a : Bag (Raw M X)) := ∃ h, rawMark γ s h=a

theorem read_maps {t u} (h : Read γ t u) :
    Weak (corresponds γ) t u ∧ Weak (fun a s => corresponds γ s a) u t ∧
    everywhere Set.Nonempty t := by
  induction h with
  | node hn l _ ih =>
    rw [everywhere_node]
    refine ⟨.hit ⟨hn,rfl⟩ ?_,.hit ⟨hn,rfl⟩ ?_,hn,?_⟩
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact .skip (List.mem_map.mpr ⟨p,hp,rfl⟩) (ih p hp).1
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact .skip (List.mem_map.mpr ⟨p,hp,rfl⟩) (ih p hp).2.1
    intro x hx
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
    exact (ih p hp).2.2

theorem read_exists (t) (h : everywhere Set.Nonempty t) : ∃ u, Read γ t u := by
  revert h
  apply Tree.pieces_induction (P := fun x => everywhere Set.Nonempty x → ∃ u, Read γ x u) t
  intro s l _ ih h
  rw [everywhere_node] at h
  choose f hf using fun i : {i // i ∈ l} => ih _ i.property (h.2 _ i.property)
  let w := l.attach.map fun i => (i.val,f i)
  have e : w.map Prod.fst=l := by simp [w,Function.comp_def]
  have k : ∀ i ∈ w, Read γ i.1 i.2 := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    exact hf j
  have a := Read.node h.1 w k
  rw [e] at a
  exact ⟨_,a⟩

def weight [Preorder D] (s t : Set D) := ∀ i ∈ s, ∃ j ∈ t, i ≤ j

variable [Finite M]

theorem View.mark_order {s t : Set (Slice M v.carrier)} {a b}
    (h : corresponds v.raw s a) (k : corresponds v.raw t b) :
    lift (rawLe r) a b ↔ weight s t := by
  classical
  obtain ⟨hs,rfl⟩ := h
  obtain ⟨ht,rfl⟩ := k
  constructor
  · intro d x hx
    obtain ⟨y,hy,e⟩ := d (v.raw x) ((toFinite _).mem_toFinset.mpr ⟨x,hx,rfl⟩)
    obtain ⟨j,hj,rfl⟩ := (toFinite _).mem_toFinset.mp hy
    exact ⟨j,hj,(v.raw_order _ _).mp e⟩
  intro d x hx
  obtain ⟨i,hi,rfl⟩ := (toFinite _).mem_toFinset.mp hx
  obtain ⟨j,hj,k⟩ := d i hi
  exact ⟨v.raw j,(toFinite _).mem_toFinset.mpr ⟨j,hj,rfl⟩,(v.raw_order _ _).mpr k⟩

theorem View.tree_order {t u : Template (Slice M v.carrier)} {x y}
    (i : Read v.raw t x) (j : Read v.raw u y) :
    templateLe r x y ↔ Weak weight t u := by
  obtain ⟨tx,xt,_⟩ := read_maps _ i
  obtain ⟨uy,yu,_⟩ := read_maps _ j
  constructor
  · intro m
    let p := fun s b => ∃ a, corresponds (v.raw (M := M)) s a ∧ lift (rawLe r) a b
    have k := Weak.compose (p := p) (s := lift (rawLe r)) (fun a b => ⟨_,a,b⟩) tx m
    exact Weak.compose (p := weight) (fun ⟨_,e,f⟩ g => (v.mark_order e g).mp f) k yu
  intro m
  let p := fun a b => ∃ s, corresponds (v.raw (M := M)) s a ∧ weight s b
  have k := Weak.compose (s := weight) (r := fun y z => corresponds v.raw z y) (p := p) (fun a b => ⟨_,a,b⟩) xt m
  exact Weak.compose (p := lift (rawLe r)) (fun ⟨_,e,f⟩ g => (v.mark_order e g).mpr f) k uy

def bounded [Preorder D] (K : ℕ) (S : Set (Template D)) :=
  (∀ t ∈ S, vertices t ≤ K ∧ everywhere Set.Nonempty t) ∧
  ∀ t ∈ S, ∀ u, vertices u ≤ K → everywhere Set.Nonempty u → Weak weight u t → u ∈ S

theorem View.exact_window (K : ℕ) (S : Set (Template (Slice M v.carrier))) :
    (∃ a : Lower (templateLe (M := M) r), restrict v.raw K a.val=S) ↔ bounded K S := by
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨?_,?_⟩
    · rintro t ⟨sz,x,_,hx⟩
      exact ⟨sz,(read_maps _ hx).2.2⟩
    rintro t ⟨_,x,hx,tx⟩ u sz ne w
    obtain ⟨y,uy⟩ := read_exists v.raw u ne
    exact ⟨sz,y,a.property ((v.tree_order uy tx).mpr w) hx,uy⟩
  intro h
  let L := templateLe (M := M) r
  let a : Lower L := ⟨{x | ∃ t ∈ S, ∃ y, Read v.raw t y ∧ L x y},by
    rintro x y k ⟨t,ht,z,u,m⟩
    exact ⟨t,ht,z,u,trans_of L k m⟩⟩
  refine ⟨a,?_⟩
  ext t
  constructor
  · rintro ⟨sz,x,⟨u,hu,y,uy,k⟩,tx⟩
    exact h.2 _ hu _ sz (read_maps _ tx).2.2 ((v.tree_order tx uy).mp k)
  intro ht
  obtain ⟨sz,ne⟩ := h.1 t ht
  obtain ⟨x,tx⟩ := read_exists v.raw t ne
  exact ⟨sz,x,⟨t,ht,x,tx,refl_of L x⟩,tx⟩

end Presentation
end Covering
