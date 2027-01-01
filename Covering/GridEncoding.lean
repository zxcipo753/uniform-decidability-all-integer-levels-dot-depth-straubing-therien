module

public import Covering.Grids

@[expose] public section
open Set
namespace Covering
namespace Grid
open Presentation

variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}

abbrev Inc (M : Type) [Monoid M] [Finite M] (c : Sizes) (n : ℕ) {w v : Sizes} (p : w ≤ v) :=
  link M p (le_refl c) n

/-- A single raw vocabulary for all choices of widths. Raising a width can
add dominated generators, so the two codes need only dominate each other. -/
structure Dictionary (M : Type) [Monoid M] [Finite M] (c : Sizes) (n : ℕ) where
  X : Domain
  Y : Type
  fin : Finite Y
  ne : Nonempty Y
  ideals : WellQuasiOrdered ((· ≤ ·) : Presentation.Lower X.rel → _ → Prop)
  code : ∀ w, Col (sorts M w c n) → Raw Y X.sort
  test : ∀ w a b, rawLe X.rel (code w a) (code w b) ↔ a ≤ b
  stable : ∀ {w v} (p : w ≤ v) a,
    rawLe X.rel (code w a) (code v ((Inc M c n p).liftCol a)) ∧
    rawLe X.rel (code v ((Inc M c n p).liftCol a)) (code w a)

attribute [instance] Dictionary.fin Dictionary.ne

namespace Dictionary
variable (J : Dictionary M c n) {w v : Sizes}

abbrev Mark (J : Dictionary M c n) := Bag (Raw J.Y J.X.sort)
abbrev Term (J : Dictionary M c n) := Tree J.Mark
abbrev rel (J : Dictionary M c n) := templateLe (M := J.Y) J.X.rel
abbrev Piece (M : Type) [Monoid M] [Finite M] (c : Sizes) (n : ℕ) (w : Sizes) :=
  D (sorts M w c n) (w n)

theorem marks (s t : Set (Col (sorts M w c n))) (a b)
    (h : corresponds (J.code w) s a) (k : corresponds (J.code w) t b) :
    lift (rawLe J.X.rel) a b ↔ Presentation.weight s t := by
  classical
  obtain ⟨hs,rfl⟩ := h
  obtain ⟨ht,rfl⟩ := k
  constructor
  · intro m i hi
    obtain ⟨_,hj₀,l⟩ := m _ ((toFinite _).mem_toFinset.mpr ⟨i,hi,rfl⟩)
    obtain ⟨j,hj,rfl⟩ := (toFinite _).mem_toFinset.mp hj₀
    exact ⟨j,hj,(J.test w i j).mp l⟩
  intro m x hx
  obtain ⟨i,hi,rfl⟩ := (toFinite _).mem_toFinset.mp hx
  obtain ⟨j,hj,l⟩ := m i hi
  exact ⟨_,(toFinite _).mem_toFinset.mpr ⟨j,hj,rfl⟩,(J.test _ _ _).mpr l⟩

noncomputable def term (w) := readTree (J.code w)

theorem reads {t} (h : everywhere Set.Nonempty t) : Read (J.code w) t (J.term w t) := by
  obtain ⟨u,hu⟩ := read_exists (J.code w) t h
  unfold term
  rwa [read_unique _ hu]

theorem terms {t u} (h : everywhere Set.Nonempty t) (k : everywhere Set.Nonempty u) :
    J.rel (J.term w t) (J.term w u) ↔ Weak Presentation.weight t u := by
  obtain ⟨tx,xt,_⟩ := read_maps _ (J.reads h)
  obtain ⟨uy,yu,_⟩ := read_maps _ (J.reads k)
  constructor
  · intro m
    let p := fun s b => ∃ a, corresponds (J.code w) s a ∧ lift (rawLe J.X.rel) a b
    have z := Weak.compose (p := p) (s := lift (rawLe J.X.rel)) (fun a b => ⟨_,a,b⟩) tx m
    exact Weak.compose (p := Presentation.weight)
      (fun ⟨_,e,f⟩ g => (J.marks _ _ _ _ e g).mp f) z yu
  intro m
  let p := fun a b => ∃ s, corresponds (J.code w) s a ∧ Presentation.weight s b
  have z := Weak.compose (s := Presentation.weight) (r := fun a s => corresponds (J.code w) s a)
    (p := p) (fun a b => ⟨_,a,b⟩) xt m
  exact Weak.compose (p := lift (rawLe J.X.rel))
    (fun ⟨_,e,f⟩ g => (J.marks _ _ _ _ e g).mpr f) z uy

theorem same_term (p : w ≤ v) {t : Test (sorts M w c n)} (h : everywhere Set.Nonempty t) :
    let u := (Inc M c n p).liftT t
    J.rel (J.term w t) (J.term v u) ∧ J.rel (J.term v u) (J.term w t) := by
  classical
  let f := Inc M c n p
  obtain ⟨tx,xt,_⟩ := read_maps _ (J.reads h)
  obtain ⟨uy,yu,_⟩ := read_maps _ (J.reads ((f.lift_marks _).mpr h))
  obtain ⟨tu,ut⟩ := f.lift_weak t
  let r (a : J.Mark) (s : Set (Col (sorts M v c n))) :=
    ∃ b, corresponds (J.code w) b a ∧ f.liftCol '' b=s
  have l := Weak.compose (r := fun a s => corresponds (J.code w) s a) (s := fun a b => f.liftCol '' a = b) (p := r) (fun a b => ⟨_,a,b⟩) xt tu
  have d := Weak.compose (r := fun b a => f.liftCol '' a = b) (s := corresponds (J.code w)) (p := fun s a => r a s) (fun a b => ⟨_,b,a⟩) ut tx
  constructor
  · refine Weak.compose (p := lift (rawLe J.X.rel)) ?_ l uy
    rintro _ _ _ ⟨s,⟨hs,rfl⟩,rfl⟩ ⟨_,rfl⟩ x hx
    obtain ⟨i,hi,rfl⟩ := (toFinite _).mem_toFinset.mp hx
    exact ⟨_,(toFinite _).mem_toFinset.mpr ⟨_,⟨i,hi,rfl⟩,rfl⟩,(J.stable p i).1⟩
  refine Weak.compose (p := lift (rawLe J.X.rel)) ?_ yu d
  rintro _ _ _ ⟨_,rfl⟩ ⟨s,⟨hs,rfl⟩,rfl⟩ x hx
  obtain ⟨_,⟨i,hi,rfl⟩,rfl⟩ := (toFinite _).mem_toFinset.mp hx
  exact ⟨_,(toFinite _).mem_toFinset.mpr ⟨i,hi,rfl⟩,(J.stable p i).2⟩

theorem finite_mem (E : Piece M c n w) : E.val.Finite :=
  (finite_trees (w n)).subset fun _ h => (E.property.1 _ h).1

noncomputable def record (E : Piece M c n w) := ((finite_mem E).image (J.term w)).toFinset

theorem record_test (E F : Piece M c n w) :
    Presentation.dominates J.rel (J.record E) (J.record F) ↔ E ≤ F := by
  classical
  constructor
  · intro m t ht
    obtain ⟨_,hu₀,k⟩ := m _ ((Set.Finite.mem_toFinset _).mpr ⟨t,ht,rfl⟩)
    obtain ⟨u,hu,rfl⟩ := (Set.Finite.mem_toFinset _).mp hu₀
    obtain ⟨sz,ne⟩ := E.property.1 _ ht
    exact F.property.2 _ hu _ sz ne ((J.terms ne (F.property.1 _ hu).2).mp k)
  intro h x hx
  obtain ⟨t,ht,rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
  exact ⟨_,(Set.Finite.mem_toFinset _).mpr ⟨t,h ht,rfl⟩,refl_of J.rel _⟩

theorem record_stable (p : w ≤ v) (E : Piece M c n w) :
    let F := (Inc M c n p).large (v n) E
    Presentation.dominates J.rel (J.record E) (J.record (w := v) F) ∧
    Presentation.dominates J.rel (J.record (w := v) F) (J.record E) := by
  classical
  let f := Inc M c n p
  constructor
  · intro x hx
    obtain ⟨t,ht,rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
    exact ⟨_,(Set.Finite.mem_toFinset _).mpr ⟨_,f.lift_mem (p n) E ht,rfl⟩,
      (J.same_term p (E.property.1 _ ht).2).1⟩
  intro x hx
  obtain ⟨u,⟨_,ne,t,ht,m⟩,rfl⟩ := (Set.Finite.mem_toFinset _).mp hx
  have z := (E.property.1 _ ht).2
  exact ⟨_,(Set.Finite.mem_toFinset _).mpr ⟨t,ht,rfl⟩,trans_of J.rel
    ((J.terms ne ((f.lift_marks t).mpr z)).mpr m) (J.same_term p z).2⟩

end Dictionary
end Grid
end Covering
