module

public import Covering.ProjectedTests

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
noncomputable section

variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}
variable (J : Dictionary M c n)

abbrev Ideals (J : Dictionary M c n) := Presentation.Lower J.rel
abbrev Paint (J : Dictionary M c n) := Full J.Y J.X.sort J.X.rel
abbrev Written (J : Dictionary M c n) := Forest J.Y J.X.sort J.X.rel

def readAt (a : J.Ideals) (w : Sizes) : Piece M c n w :=
  ⟨{t | vertices t ≤ w n ∧ everywhere Set.Nonempty t ∧ J.term w t ∈ a.val},
    fun _ h => ⟨h.1,h.2.1⟩,fun _ h _ sz ne e =>
      ⟨sz,ne,a.property ((J.terms ne h.2.1).mpr e) h.2.2⟩⟩

theorem readAt_eq (a : J.Ideals) (w : Sizes) :
    (J.readAt a w).val=restrict (J.code w) (w n) a.val := by
  ext t
  constructor
  · rintro ⟨sz,ne,h⟩
    exact ⟨sz,_,h,J.reads ne⟩
  rintro ⟨sz,u,hu,r⟩
  exact ⟨sz,(read_maps _ r).2.2,(show J.term w t=u from read_unique _ r).symm ▸ hu⟩

def assemble (a : J.Ideals) : Limit M c n := by
  refine ⟨J.readAt a,?_⟩
  intro w v p
  apply Subtype.ext
  ext t
  erw [(Inc M c n p).small_iff (p n)]
  constructor
  · rintro ⟨sz,_,ne,h⟩
    have e := ((Inc M c n p).lift_marks _).mp ne
    exact ⟨sz,e,a.property (J.same_term p e).1 h⟩
  rintro ⟨sz,ne,h⟩
  exact ⟨sz,by rw [Link.lift_size]; exact sz.trans (p n),
    ((Inc M c n p).lift_marks _).mpr ne,a.property (J.same_term p ne).2 h⟩

theorem assemble_mono : Monotone J.assemble := by
  rintro a b h w t ⟨sz,ne,m⟩
  exact ⟨sz,ne,h m⟩

theorem rebuild (d : Limit M c n) : J.assemble (J.languageAt d) = d := by
  apply le_antisymm
  · apply J.reflects
    rintro _ ⟨_,_,⟨_,_,k⟩,e⟩
    exact (J.languageAt d).property e k
  exact fun w t h => ⟨(d.val w).property.1 t h |>.1,(d.val w).property.1 t h |>.2,
    w,t,h,refl_of J.rel _⟩

def denseCode :=
  ∀ a : Raw J.Y J.X.sort, ∀ᶠ w : Sizes in atTop,
    ∃ i, rawLe J.X.rel a (J.code w i) ∧ rawLe J.X.rel (J.code w i) a

theorem eventually_finite {X : Type} (f : Finset X) (p : X → Sizes → Prop)
    (h : ∀ x ∈ f, ∀ᶠ w in atTop, p x w) : ∀ᶠ w in atTop, ∀ x ∈ f, p x w := by
  classical
  induction f using Finset.induction_on with
  | empty => exact Eventually.of_forall (by simp)
  | @insert x f _ ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    exact h.1.and (ih h.2)

theorem denseMark (h : J.denseCode) (a : J.Mark) :
    ∀ᶠ w : Sizes in atTop, ∃ s : Set (Col (sorts M w c n)), ∃ ne : s.Nonempty,
      lift (rawLe J.X.rel) a (rawMark (J.code w) s ne) ∧
      lift (rawLe J.X.rel) (rawMark (J.code w) s ne) a := by
  classical
  filter_upwards [eventually_finite a.val _ (fun x _ => h x)] with w m
  choose g hg using fun i : ↥a.val => m i.val i.property
  have : Nonempty ↥a.val := by
    obtain ⟨x,hx⟩ := a.property
    exact ⟨x,hx⟩
  refine ⟨range g,range_nonempty _,?_,?_⟩
  · intro i hi
    let z : ↥a.val := ⟨i,hi⟩
    exact ⟨_,(toFinite _).mem_toFinset.mpr ⟨_,⟨z,rfl⟩,rfl⟩,(hg z).1⟩
  intro i hi
  obtain ⟨_,⟨z,rfl⟩,rfl⟩ := (toFinite _).mem_toFinset.mp hi
  exact ⟨_,z.property,(hg z).2⟩

theorem denseTerm (h : J.denseCode) (t : J.Term) :
    ∀ᶠ w : Sizes in atTop, ∃ u : Test (sorts M w c n), everywhere Set.Nonempty u ∧
      J.rel t (J.term w u) ∧ J.rel (J.term w u) t ∧ vertices u=vertices t := by
  classical
  let R (s : J.Term) (w : Sizes) := ∃ u : Test (sorts M w c n), everywhere Set.Nonempty u ∧
      J.rel s (J.term w u) ∧ J.rel (J.term w u) s ∧ vertices u=vertices s
  apply Tree.pieces_induction (P := fun s => ∀ᶠ w in atTop, R s w) t
  intro a l _ ih
  filter_upwards [J.denseMark h a,eventually_finite l.toFinset R
    (fun x hx => ih x (List.mem_toFinset.mp hx))] with w head kids
  obtain ⟨s,ne,le,ge⟩ := head
  choose g hg using fun i : {i // i ∈ l} => kids i.val (List.mem_toFinset.mpr i.property)
  let u := Tree.node s (l.attach.map g)
  have e : J.term w u = .node (rawMark (J.code w) s ne) (l.attach.map fun i => J.term w (g i)) := by
    simp [term,u,readTree,ne,Function.comp_def]
  refine ⟨u,?_,?_,?_,?_⟩
  · simp only [u,everywhere_node,ne,true_and,List.forall_mem_map]
    exact fun i _ => (hg i).1
  · rw [e]
    exact .hit le fun t ht => .skip (List.mem_map.mpr
      ⟨⟨t,ht⟩,List.mem_attach _ _,rfl⟩) (hg ⟨t,ht⟩).2.1
  · rw [e]
    refine .hit ge ?_
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact .skip i.property (hg i).2.2.1
  simp only [u,vertices_node,List.map_map]
  rw [List.map_congr_left (l := l.attach) (f := vertices ∘ g)
    (g := vertices ∘ Subtype.val) (fun i _ => (hg i).2.2.2)]
  simp [Function.comp_def]

theorem wide (n K : ℕ) : ∀ᶠ w : Sizes in atTop, K ≤ w n :=
  (eventually_ge_atTop (fun _ : ℕ => K)).mono (fun _ h => h n)

theorem recover (h : J.denseCode) (a : J.Ideals) :
    J.languageAt (J.assemble a) = a := by
  apply le_antisymm
  · rintro _ ⟨_,_,⟨_,_,k⟩,e⟩
    exact a.property e k
  intro t ht
  obtain ⟨w,⟨u,ne,le,ge,sz⟩,k⟩ := ((J.denseTerm h t).and (wide n (vertices t))).exists
  exact ⟨w,u,⟨sz.trans_le k,ne,a.property ge ht⟩,le⟩

end
end Dictionary
end Grid
end Covering
