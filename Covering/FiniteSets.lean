module

public import Covering.Inclusion

@[expose] public section
open Set
namespace Covering
namespace Presentation
variable {M X : Type} {r : X → X → Prop}

def lower (r : X → X → Prop) (S : Set X) := ∀ ⦃x y⦄, r x y → y ∈ S → x ∈ S

theorem list_dom {a b : List X} (h : List.SublistForall₂ r a b) :
    ∀ x ∈ a, ∃ y ∈ b, r x y := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with e|m
    · subst x; exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨y,hy,k⟩ := ih x m
    exact ⟨y,List.mem_cons_of_mem _ hy,k⟩
  | cons_right _ ih =>
    intro x hx
    obtain ⟨y,hy,k⟩ := ih x hx
    exact ⟨y,List.mem_cons_of_mem _ hy,k⟩

variable [IsPreorder X r]
instance : IsPreorder (Finset X) (dominates r) where
  refl _ x hx := ⟨x,hx,refl_of r _⟩
  trans _ _ _ h k x hx := by
    obtain ⟨y,hy,d⟩ := h x hx
    obtain ⟨z,hz,e⟩ := k y hy
    exact ⟨z,hz,trans_of r d e⟩

instance : IsPreorder (Bag X) (lift r) where
  refl _ := refl_of (dominates r) _
  trans _ _ _ := trans_of (dominates r)

theorem finset_wqo (wqo : WellQuasiOrdered r) : WellQuasiOrdered (dominates r) := by
  have h := (partiallyWellOrderedOn_univ_iff.mpr wqo).partiallyWellOrderedOn_sublistForall₂ r
  intro f
  obtain ⟨i,j,hij,m⟩ := h.exists_lt (f := fun n => (f n).toList) fun _ _ _ => mem_univ _
  exact ⟨i,j,hij,by simpa [dominates] using list_dom m⟩

theorem bag_wqo (wqo : WellQuasiOrdered r) : WellQuasiOrdered (lift r) := by
  intro f
  exact finset_wqo wqo (fun n => (f n).val)

theorem rectangles (wqo : WellQuasiOrdered r) (S : Set (Finset X))
    (h : lower (dominates r) S) :
    ∃ V : Finset (Set X), (∀ v ∈ V, lower r v) ∧
      ∀ a, a ∈ S ↔ ∃ v ∈ V, ∀ x ∈ a, x ∈ v := by
  classical
  obtain ⟨B,fin,bad,gen⟩ := finite_obstructions (finset_wqo wqo) Sᶜ
  let : Finite B := fin.to_subtype
  let I := ∀ b : B, ↥b.val
  let f (i : I) := {x | ∀ b : B, ¬r (i b).val x}
  let V := (finite_range f).toFinset
  refine ⟨V,?_,?_⟩
  · intro v hv
    obtain ⟨i,rfl⟩ := (finite_range f).mem_toFinset.mp hv
    exact fun x y e k b m => k b (trans_of r m e)
  intro a
  constructor
  · intro ha
    have avoid (b : B) : ∃ x : ↥b.val, ∀ y ∈ a, ¬r x.val y := by
      by_contra! no
      exact bad b.property (h (show dominates r b.val a from fun x hx => no ⟨x,hx⟩) ha)
    choose i hi using avoid
    exact ⟨f i,(finite_range f).mem_toFinset.mpr ⟨i,rfl⟩,fun y hy b => hi b y hy⟩
  rintro ⟨v,hv,m⟩
  obtain ⟨i,rfl⟩ := (finite_range f).mem_toFinset.mp hv
  by_contra no
  obtain ⟨b,hb,e⟩ := gen a no
  let j : B := ⟨b,hb⟩
  obtain ⟨y,hy,k⟩ := e _ (i j).property
  exact m y hy j k

def rawLe (r : X → X → Prop) (a b : Raw M X) :=
  a.1=b.1 ∧ dominates r a.2 b.2

instance : IsPreorder (Raw M X) (rawLe r) where
  refl _ := ⟨rfl,refl_of (dominates r) _⟩
  trans _ _ _ h k := ⟨h.1.trans k.1,trans_of (dominates r) h.2 k.2⟩

variable [Finite M]

theorem raw_wqo (wqo : WellQuasiOrdered r) : WellQuasiOrdered (rawLe (M := M) r) :=
  (show WellQuasiOrdered (@Eq M) from Finite.wellQuasiOrdered _).prod (finset_wqo wqo)

theorem alternative (wqo : WellQuasiOrdered r) (S : Set (Raw M X))
    (h : lower (rawLe r) S) (ne : S.Nonempty) :
    ∃ b : Bag (Full M X r), ∀ x, x ∈ S ↔ ∃ y ∈ b.val, fits x y := by
  classical
  choose V hv spec using fun m : M => rectangles wqo {a | (m,a) ∈ S}
    (fun _ _ k => h ⟨rfl,k⟩)
  let I := Σ m : M, ↥(V m)
  let f (i : I) : Full M X r := ⟨i.1,i.2.val,hv i.1 _ i.2.property⟩
  let b := (finite_range f).toFinset
  have eq (x : Raw M X) : x ∈ S ↔ ∃ y ∈ b, fits x y := by
    rcases x with ⟨m,a⟩
    constructor
    · intro k
      obtain ⟨v,hv',l⟩ := (spec m a).mp k
      exact ⟨_,(finite_range f).mem_toFinset.mpr ⟨⟨m,v,hv'⟩,rfl⟩,rfl,l⟩
    rintro ⟨y,hy,e,k⟩
    obtain ⟨⟨n,v⟩,rfl⟩ := (finite_range f).mem_toFinset.mp hy
    change m=n at e
    subst m
    exact (spec n a).mpr ⟨v.val,v.property,k⟩
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,_⟩ := (eq x).mp hx
  exact ⟨⟨b,y,hy⟩,eq⟩

theorem alternatives (wqo : WellQuasiOrdered r) (S : Set (Bag (Raw M X)))
    (h : lower (lift (rawLe r)) S) (ne : S.Nonempty) :
    ∃ b : Label M X r, ∀ x, x ∈ S ↔ permits x b := by
  classical
  let T := {a : Finset (Raw M X) | ∀ hn : a.Nonempty, (⟨a,hn⟩ : Bag _) ∈ S}
  have low : lower (dominates (rawLe r)) T := by
    intro a b e hb hn
    obtain ⟨x,hx⟩ := hn
    obtain ⟨y,hy,_⟩ := e x hx
    exact h (show lift (rawLe r) ⟨a,_⟩ ⟨b,⟨y,hy⟩⟩ from e) (hb ⟨y,hy⟩)
  obtain ⟨V,hV,eq⟩ := rectangles (raw_wqo wqo) T low
  let I := {v : Set (Raw M X) // v ∈ V ∧ v.Nonempty}
  have fi : Finite I := (V.finite_toSet.subset (show {v | v ∈ V ∧ v.Nonempty} ⊆
    (V : Set (Set (Raw M X))) from fun _ hv => hv.1)).to_subtype
  choose f hf using fun i : I => alternative wqo i.val (hV _ i.property.1) i.property.2
  let b := (finite_range f).toFinset
  have cert (x : Bag (Raw M X)) : x ∈ S ↔ ∃ e ∈ b, lift fits x e := by
    constructor
    · intro hx
      obtain ⟨v,hv,k⟩ := (eq x.val).mp (fun _ => hx)
      obtain ⟨a,ha⟩ := x.property
      let i : I := ⟨v,hv,a,k a ha⟩
      exact ⟨_,(finite_range f).mem_toFinset.mpr ⟨i,rfl⟩,fun y hy => (hf i y).mp (k y hy)⟩
    rintro ⟨e,he,k⟩
    obtain ⟨i,rfl⟩ := (finite_range f).mem_toFinset.mp he
    exact (eq x.val).mpr ⟨_,i.property.1,fun a ha => (hf i a).mpr (k a ha)⟩ x.property
  obtain ⟨x,hx⟩ := ne
  obtain ⟨y,hy,_⟩ := (cert x).mp hx
  exact ⟨⟨b,y,hy⟩,cert⟩

end Presentation
end Covering
