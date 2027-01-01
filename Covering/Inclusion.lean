module

public import Covering.ForestTest

@[expose] public section
open Set
namespace Covering
namespace Presentation

abbrev Bag (A : Type) := {s : Finset A // s.Nonempty}
abbrev Raw (M X : Type) := M × Finset X

/-- The tag records the label and the whole grade vector. The disjoint sum X
indexes the raw templates of all higher coordinates. -/
structure Full (M X : Type) (r : X → X → Prop) where
  tag : M
  data : Set X
  lower : ∀ ⦃x y⦄, r x y → y ∈ data → x ∈ data

variable {M X A B : Type} {r : X → X → Prop}

def dominates (p : A → B → Prop) (a : Finset A) (b : Finset B) :=
  ∀ x ∈ a, ∃ y ∈ b, p x y

def lift (p : A → B → Prop) (a : Bag A) (b : Bag B) := dominates p a.val b.val

def fits (a : Raw M X) (b : Full M X r) :=
  a.1=b.tag ∧ ∀ x ∈ a.2, x ∈ b.data

def below (a b : Full M X r) := a.tag=b.tag ∧ a.data ⊆ b.data

abbrev Label (M X : Type) (r : X → X → Prop) := Bag (Bag (Full M X r))
abbrev Forest (M X : Type) (r : X → X → Prop) := Finset (Tree (Label M X r))

def permits (a : Bag (Raw M X)) (b : Label M X r) :=
  ∃ e ∈ b.val, lift fits a e

theorem separates (a : Full M X r) (b : Bag (Full M X r)) (h : ∀ c ∈ b.val, ¬below a c) :
    ∃ x : Raw M X, fits x a ∧ ∀ c ∈ b.val, ¬fits x c := by
  classical
  have avoid (c : ↥b.val) : ∃ s : Finset X, (∀ i ∈ s, i ∈ a.data) ∧
      (a.tag=c.val.tag → ∃ i ∈ s, i ∉ c.val.data) := by
    by_cases e : a.tag=c.val.tag
    · obtain ⟨i,hi,hc⟩ := not_subset.mp (fun m => h c.val c.property ⟨e,m⟩)
      exact ⟨{i},by simpa using hi,fun _ => ⟨i,Finset.mem_singleton_self _,hc⟩⟩
    exact ⟨∅,by simp,fun k => False.elim (e k)⟩
  choose f hf using avoid
  refine ⟨(a.tag,b.val.attach.biUnion f),⟨rfl,?_⟩,?_⟩
  · intro i hi
    obtain ⟨c,_,m⟩ := Finset.mem_biUnion.mp hi
    exact (hf c).1 i m
  rintro c hc ⟨e,m⟩
  obtain ⟨i,hi,no⟩ := (hf ⟨c,hc⟩).2 e
  exact no (m i (Finset.mem_biUnion.mpr ⟨⟨c,hc⟩,Finset.mem_attach _ _,hi⟩))

theorem reflect_label (a b : Label M X r) :
    lift (lift below) a b ↔ ∀ t, permits t a → permits t b := by
  classical
  constructor
  · rintro h t ⟨p,hp,k⟩
    obtain ⟨q,hq,m⟩ := h p hp
    refine ⟨q,hq,?_⟩
    intro x hx
    obtain ⟨y,hy,e,d⟩ := k x hx
    obtain ⟨z,hz,i,s⟩ := m y hy
    exact ⟨z,hz,e.trans i,fun w hw => s (d w hw)⟩
  intro all p hp
  by_contra no
  have failed (q : ↥b.val) : ∃ x : Raw M X, (∃ c ∈ p.val, fits x c) ∧
      ∀ d ∈ q.val.val, ¬fits x d := by
    have h : ¬lift below p q.val := fun m => no ⟨_,q.property,m⟩
    unfold lift dominates at h
    push Not at h
    obtain ⟨c,hc,fail⟩ := h
    obtain ⟨x,hx,k⟩ := separates c q.val fail
    exact ⟨x,⟨c,hc,hx⟩,k⟩
  choose f hf using failed
  let t : Bag (Raw M X) := ⟨b.val.attach.image f,b.val.attach_nonempty_iff.mpr b.property |>.image f⟩
  have yes : permits t a := by
    refine ⟨p,hp,?_⟩
    intro x hx
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hf q).1
  obtain ⟨q,hq,k⟩ := all t yes
  let i : ↥b.val := ⟨q,hq⟩
  obtain ⟨d,hd,ha⟩ := k (f i) (Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩)
  exact (hf i).2 _ hd ha

theorem label_occurs (b : Label M X r) : ∃ a, permits a b := by
  classical
  obtain ⟨p,hp⟩ := b.property
  obtain ⟨c,hc⟩ := p.property
  refine ⟨⟨{(c.tag,∅)},Finset.singleton_nonempty _⟩,p,hp,?_⟩
  intro x hx
  obtain rfl := Finset.mem_singleton.mp hx
  exact ⟨c,hc,rfl,by simp⟩

theorem inclusion (P Q : Forest M X r) :
    language permits P ⊆ language permits Q ↔ mapsTo (lift (lift below)) P Q :=
  language_iff permits reflect_label label_occurs P Q

end Presentation
end Covering
