module

public import Covering.Limit
public import Covering.Downsets
public import Covering.Certificate

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {X M D : Type} {r : X → X → Prop}

theorem language_lower (P : Forest M X r) :
    lower (templateLe r) (language permits P) := by
  rintro x y h ⟨t,ht,w⟩
  refine ⟨t,ht,Weak.compose (r := lift (rawLe r)) (s := permits) ?_ h w⟩
  rintro a b c ab ⟨p,hp,k⟩
  refine ⟨p,hp,?_⟩
  intro i hi
  obtain ⟨j,hj,e,below⟩ := ab i hi
  obtain ⟨v,hv,f,fit⟩ := k j hj
  refine ⟨v,hv,e.trans f,?_⟩
  intro u hu
  obtain ⟨z,hz,g⟩ := below u hu
  exact v.lower g (fit _ hz)

variable [Finite D] (γ : D → Raw M X)

noncomputable def readTree [Nonempty M] : Template D → TemplateAt M X
  | .node s l => by
    classical
    exact .node (if h : s.Nonempty then rawMark γ s h else
      ⟨{(Classical.arbitrary M,∅)},Finset.singleton_nonempty _⟩) (l.map readTree)

theorem read_unique [Nonempty M] {t u} (h : Read γ t u) : readTree γ t=u := by
  classical
  induction h with
  | node hn l _ ih =>
    rw [readTree,dite_eq_left hn,List.map_map]
    exact congrArg (Tree.node _) (List.map_congr_left fun i hi => ih i hi)

abbrev Window (K : ℕ) (r : X → X → Prop) :=
  ↥(range (fun x : Lower (templateLe (M := M) r) => restrict γ K x.val))

variable (K : ℕ)

def window (x : Lower (templateLe (M := M) r)) : Window γ K r := ⟨_,x,rfl⟩

theorem finite_window : Finite (Window γ K r) := by
  apply Set.Finite.to_subtype
  refine (finite_trees (B := Set D) K).powerset.subset ?_
  rintro _ ⟨x,rfl⟩ t h
  exact h.1

noncomputable def record [Nonempty M] (s : Window γ K r) : Finset (TemplateAt M X) :=
  (((finite_trees (B := Set D) K).subset (show s.val ⊆ _ by
    obtain ⟨x,e⟩ := s.property
    rw [← e]; exact fun _ h => h.1)).image (readTree γ)).toFinset

theorem window_adj [Nonempty M] (s : Window γ K r) (x : Lower (templateLe (M := M) r)) :
    (∀ i ∈ record γ K s, i ∈ x.val) ↔ s ≤ window γ K x := by
  classical
  unfold record
  change _ ↔ s.val ⊆ restrict γ K x.val
  constructor
  · intro h t ht
    have a : readTree γ t ∈ x.val :=
      h _ ((Set.Finite.mem_toFinset _).mpr ⟨t,ht,rfl⟩)
    obtain ⟨y,eq⟩ := s.property
    rw [← eq] at ht
    obtain ⟨size,u,_,k⟩ := ht
    exact ⟨size,_,a,by rwa [read_unique γ k]⟩
  intro h i hi
  obtain ⟨t,ht,rfl⟩ := (Set.Finite.mem_toFinset _).mp hi
  obtain ⟨_,u,hu,k⟩ := h ht
  rwa [read_unique γ k]

/-- A view describes a finite restriction of a product of upper coordinates.
The finite list recovers the lift as its generated lower set. -/
structure View (r : X → X → Prop) (mul : Lower r → Lower r → Lower r) where
  carrier : Type
  ord : PartialOrder carrier
  fin : Finite carrier
  restrictTo : Lower r → carrier
  onto : Function.Surjective restrictTo
  liftList : carrier → Finset X
  times : carrier → carrier → carrier
  adj : ∀ d a, (∀ i ∈ liftList d, i ∈ a.val) ↔ d ≤ restrictTo a
  mono : ∀ {a b c d}, a ≤ b → c ≤ d → times a c ≤ times b d
  comm : ∀ a b, restrictTo (mul a b) = times (restrictTo a) (restrictTo b)

attribute [instance] View.ord View.fin

structure Slice (M D : Type) where
  tag : M
  data : D

instance [PartialOrder D] : PartialOrder (Slice M D) where
  le x y := x.tag=y.tag ∧ x.data ≤ y.data
  le_refl _ := ⟨rfl,le_rfl⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩
  le_antisymm x y h k := by
    cases x; cases y
    exact congrArg₂ Slice.mk h.1 (le_antisymm h.2 k.2)

instance [Finite M] : Finite (Slice M D) :=
  Finite.of_injective (fun i => (i.tag,i.data)) (by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h)

structure Tags (M : Type) where
  same : M → M → Prop
  times : M → M → M

def fullOp (g : Tags M) (mul : Lower r → Lower r → Lower r) : Operation (Full M X r) where
  matchesGrade x y := g.same x.tag y.tag
  times x y := let w := mul ⟨x.data,x.lower⟩ ⟨y.data,y.lower⟩
               ⟨g.times x.tag y.tag,w.val,w.property⟩

namespace View
variable {mul : Lower r → Lower r → Lower r} (v : View r mul) (g : Tags M)

def project (x : Full M X r) : Slice M v.carrier :=
  ⟨x.tag,v.restrictTo ⟨x.data,x.lower⟩⟩

def raw (x : Slice M v.carrier) : Raw M X := (x.tag,v.liftList x.data)

theorem raw_adj (x : Slice M v.carrier) (y : Full M X r) :
    fits (v.raw x) y ↔ x ≤ v.project y :=
  and_congr_right fun _ => v.adj x.data ⟨y.data,y.lower⟩

def prod (a b c : Slice M v.carrier) :=
  g.same b.tag c.tag ∧ a.tag=g.times b.tag c.tag ∧ a.data ≤ v.times b.data c.data

theorem projection : (fullOp g mul).Projection v.project (v.prod g) := by
  constructor
  · intro a b c
    simp only [prod,project,fullOp,v.comm]
    rfl
  rintro a b c x y ⟨m,k,h⟩ ⟨e,bx⟩ ⟨f,cy⟩
  exact ⟨by rwa [← e,← f],by rwa [← e,← f],h.trans (v.mono bx cy)⟩

end View
end Presentation
end Covering
