module

public import Covering.Descriptions

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {A B X Y : Type}

def positions (P : Finset (Tree B)) := ⋃ t ∈ P, t.pieces

instance (P : Finset (Tree B)) : Finite ↥(positions P) :=
  (P.finite_toSet.biUnion (fun t _ => Tree.pieces_finite t)).to_subtype

theorem piece_self (t : Tree B) : t ∈ t.pieces := by
  cases t
  rw [Tree.pieces]
  exact mem_insert _ _

theorem piece_below {t u : Tree B} (h : u ∈ t.pieces) :
    u.pieces ⊆ t.pieces ∧ (u=t ∨ sizeOf u < sizeOf t) := by
  revert u
  apply Tree.pieces_induction (P := fun v => ∀ {u}, u ∈ v.pieces →
    u.pieces ⊆ v.pieces ∧ (u=v ∨ sizeOf u < sizeOf v)) t
  intro b l _ ih u hu
  rw [Tree.pieces] at hu
  rcases hu with rfl|m
  · exact ⟨Subset.rfl,.inl rfl⟩
  obtain ⟨v,hv,k⟩ := mem_iUnion₂.mp m
  obtain ⟨sub,e⟩ := ih v hv k
  have lt := Tree.kids_smaller (t := .node b l) hv
  exact ⟨fun _ h => by rw [Tree.pieces]; exact mem_insert_of_mem _ (mem_iUnion₂.mpr
    ⟨v,hv,sub h⟩),.inr (lt_of_le_of_lt (e.elim (fun k => k ▸ le_rfl) le_of_lt) lt)⟩

theorem piece_skip {p : A → B → Prop} {t u : Tree B} {w : Tree A}
    (h : u ∈ t.pieces) (m : Weak p w u) : Weak p w t := by
  revert h
  apply Tree.pieces_induction (P := fun v => u ∈ v.pieces → Weak p w v) t
  intro b l _ ih hu
  rw [Tree.pieces] at hu
  rcases hu with e|k
  · exact (show u = .node b l from e) ▸ m
  obtain ⟨v,hv,h⟩ := mem_iUnion₂.mp k
  exact .skip hv (ih v hv h)

def posFrame (P : Finset (Tree B)) (p : A → B → Prop) : Frame (positions P) A where
  rel x y := y.val ∈ x.val.pieces
  refl _ := piece_self _
  trans h k := (piece_below h).1 k
  allows x a := p a x.val.root

theorem pos_anti (P : Finset (Tree B)) (p : A → B → Prop) (x y : ↥(positions P))
    (h : (posFrame P p).rel x y) (k : (posFrame P p).rel y x) : x=y := by
  rcases (piece_below h).2 with e|lt
  · exact Subtype.ext e.symm
  rcases (piece_below k).2 with e|lt'
  · exact Subtype.ext e
  exact False.elim (lt.asymm lt')

theorem pos_above (P : Finset (Tree B)) (p : A → B → Prop) (t : Tree A) (x : ↥(positions P)) :
    (posFrame P p).above x t ↔ Weak p t x.val := by
  constructor
  · revert x
    apply Tree.pieces_induction (P := fun v => ∀ x : ↥(positions P),
      (posFrame P p).above x v → Weak p v x.val) t
    intro a l _ ih x h
    rw [Frame.above] at h
    obtain ⟨y,hy,ha,hk⟩ := h
    apply piece_skip hy
    have kids (u) (hu : u ∈ l) := ih u hu y (hk u hu)
    change p a y.val.root at ha
    cases he : y.val
    rw [he] at ha kids
    exact .hit ha kids
  suffices ∀ t u, Weak p t u → ∀ hu : u ∈ positions P, (posFrame P p).above ⟨u,hu⟩ t from
    fun m => this _ _ m x.property
  intro w u m
  induction m with
  | hit ha _ ih =>
    intro hu
    rw [Frame.above]
    exact ⟨_,(posFrame P p).refl _,ha,fun v hv => ih v hv hu⟩
  | @skip b l a z hz _ ih =>
    intro hu
    have sub : z ∈ (Tree.node b l).pieces := by
      rw [Tree.pieces]
      exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨z,hz,piece_self _⟩)
    obtain ⟨q,hq,m⟩ := mem_iUnion₂.mp hu
    have mem : z ∈ positions P := mem_iUnion₂.mpr ⟨q,hq,(piece_below m).1 sub⟩
    exact (posFrame P p).down (x := ⟨_,hu⟩) (y := ⟨z,mem⟩) sub (ih mem)

theorem pos_accepts (P : Finset (Tree B)) (p : A → B → Prop) (t : Tree A) :
    (posFrame P p).accepts t ↔ t ∈ language p P := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨u,hu,k⟩ := mem_iUnion₂.mp x.property
    exact ⟨u,hu,piece_skip k ((pos_above P p t x).mp h)⟩
  rintro ⟨u,hu,h⟩
  let x : ↥(positions P) := ⟨u,mem_iUnion₂.mpr ⟨u,hu,piece_self _⟩⟩
  exact ⟨x,(pos_above P p t x).mpr h⟩

end Presentation
end Covering
