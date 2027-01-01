module

public import Covering.FiniteSets
public import Covering.Obstructions
public import Covering.TreeCode

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {A B X M : Type}

theorem unpack (F : Frame X A) (p : A → B → Prop) (f : X → B)
    (label : ∀ x a, F.allows x a ↔ p a (f x)) (s : X) (t : Tree X)
    (h : increasing F s t) (u : Tree A) (w : Weak p u (Codes.liftTree f t)) :
    F.above s u := by
  let G : Frame X B := ⟨F.rel,F.refl,F.trans,fun x b => f x=b⟩
  apply w.transport F G (fun k => k) (fun {x a b} k e =>
    (label x a).mpr (by rw [show f x=b from e]; exact k))
  revert s
  clear w
  apply Tree.pieces_induction (P := fun v => ∀ x, increasing F x v →
    G.above x (Codes.liftTree f v)) t
  intro x l _ ih z hx
  rw [increasing] at hx
  rw [Codes.liftTree,Frame.above]
  refine ⟨x,hx.1,rfl,?_⟩
  intro v hv
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
  exact ih i hi x (hx.2 i hi)

theorem unfold_language [Fintype X] (F : Frame X A) (anti : ∀ x y, F.rel x y → F.rel y x → x=y)
    (p : A → B → Prop) (f : X → B) (label : ∀ x a, F.allows x a ↔ p a (f x)) :
    ∃ P : Finset (Tree B), ∀ t, t ∈ language p P ↔ F.accepts t := by
  classical
  let g := unroll F (Fintype.card X)
  let v (x) := Codes.liftTree f (g x)
  refine ⟨(finite_range v).toFinset,?_⟩
  intro t
  constructor
  · rintro ⟨u,hu,w⟩
    obtain ⟨x,rfl⟩ := (finite_range v).mem_toFinset.mp hu
    exact ⟨x,unpack F p f label x (g x) (unroll_inc F _ (F.refl x)) t w⟩
  rintro ⟨x,h⟩
  have k : Weak (fun a z => F.allows z a) t (g x) :=
    F.unroll_dominates anti _ x h _ (Finset.card_le_univ _)
  have m (q : Tree X) : Weak (fun z b => f z=b) q (Codes.liftTree f q) := by
    apply Tree.pieces_induction (P := fun w => Weak (fun z b => f z=b) w (Codes.liftTree f w)) q
    intro y l _ ih
    rw [Codes.liftTree]
    exact .hit rfl fun u hu => .skip (List.mem_map.mpr ⟨u,hu,rfl⟩) (ih u hu)
  refine ⟨_,(finite_range v).mem_toFinset.mpr ⟨x,rfl⟩,?_⟩
  exact Weak.compose (r := fun a z => F.allows z a) (s := fun z b => f z=b) (p := p)
    (fun h e => e ▸ (label _ _).mp h) k (m _)

variable {r : X → X → Prop} [IsPreorder X r]

theorem forest_frame (wqo : WellQuasiOrdered r) (S : Set (Tree X)) (lo : lower (Weak r) S) :
    ∃ (Y : Type) (_ : Fintype Y) (G : Frame Y X),
      (∀ x y, G.rel x y → G.rel y x → x=y) ∧
      (∀ y, lower r {a | G.allows y a} ∧ ∃ a, G.allows y a) ∧
      ∀ t, t ∈ S ↔ G.accepts t := by
  classical
  obtain ⟨B,fin,bad,gen⟩ := basis_exists wqo S
  let U := piecesOf B
  have hu : U.Finite := fin.biUnion fun t _ => t.pieces_finite
  let : Fintype U := hu.fintype
  let f (t : Tree X) : Set U := {u | Weak r u.val t}
  let Y := f '' S
  let G : Frame Y X := {
    rel := fun x y => y.val ⊆ x.val
    refl := fun _ => Subset.rfl
    trans := fun h k => k.trans h
    allows := fun y a => ∃ t ∈ S, f t=y.val ∧ r a t.root }
  have down (y) : lower r {a | G.allows y a} := by
    rintro a b h ⟨t,ht,e,k⟩
    exact ⟨t,ht,e,trans_of r h k⟩
  refine ⟨Y,inferInstance,G,fun _ _ h k => Subtype.ext (Subset.antisymm k h),
    fun y => ⟨down y,?_⟩,?_⟩
  · obtain ⟨t,ht,e⟩ := y.property
    exact ⟨_,t,ht,e,refl_of r _⟩
  intro t
  constructor
  · intro ht
    have push (v : Tree X) (hv : v ∈ S) : G.above ⟨f v,v,hv,rfl⟩ v := by
      revert hv
      apply Tree.pieces_induction (P := fun w => ∀ hw : w ∈ S, G.above ⟨f w,w,hw,rfl⟩ w) v
      intro a l _ ih h
      rw [Frame.above]
      refine ⟨_,G.refl _,⟨_,h,rfl,refl_of r _⟩,?_⟩
      intro u e
      have m : Weak r u (.node a l) := .skip e (refl_of (Weak r) u)
      have sub : f u ⊆ f (.node a l) := fun {i} h' => trans_of (Weak r) h' m
      exact G.down (y := ⟨f u,u,lo m h,rfl⟩) sub (ih u e (lo m h))
    exact ⟨_,push t ht⟩
  rintro ⟨y,hy⟩
  by_contra no
  obtain ⟨u,hb,m⟩ := gen t no
  have pull : ∀ x : Y, G.above x u → ∀ w, f w=x.val → Weak r u w := by
    apply Tree.pieces_induction (P := fun v => ∀ x : Y, G.above x v → ∀ w, f w=x.val →
      Weak r v w) u
    intro a l hu' ih x hx w ew
    rw [Frame.above] at hx
    obtain ⟨z,hz,⟨v,_,ev,ha⟩,hk⟩ := hx
    have real : Weak r (.node a l) v := by
      cases v
      exact .hit ha fun i hi => ih i hi z (hk i hi) _ ev
    let i : U := ⟨.node a l,mem_iUnion₂.mpr ⟨u,hb,hu'⟩⟩
    change i ∈ f w
    rw [ew]
    apply hz
    rw [← ev]
    exact real
  obtain ⟨w,hw,ew⟩ := y.property
  exact bad hb (lo (pull y (m.transport G G (fun h => h) (fun h k => down _ h k) hy) w ew) hw)

abbrev TemplateAt (M X : Type) := Tree (Bag (Raw M X))

def templateLe (r : X → X → Prop) := Weak (lift (rawLe (M := M) r))

instance : IsPreorder (TemplateAt M X) (templateLe (M := M) r) := by
  unfold templateLe
  infer_instance

variable [Finite M]

theorem template_wqo (wqo : WellQuasiOrdered r) : WellQuasiOrdered (templateLe (M := M) r) :=
  Weak.tree_wqo (bag_wqo (raw_wqo wqo))

theorem presentation (wqo : WellQuasiOrdered r) (S : Set (TemplateAt M X))
    (lo : lower (templateLe r) S) : ∃ P : Forest M X r, S = language permits P := by
  obtain ⟨Y,fy,G,anti,h,mem⟩ := forest_frame (bag_wqo (raw_wqo wqo)) S lo
  choose f hf using fun y => alternatives wqo {a | G.allows y a} (h y).1 (h y).2
  obtain ⟨P,eq⟩ := unfold_language G anti permits f hf
  exact ⟨P,Set.ext fun t => (mem t).trans (eq t).symm⟩

end Presentation
end Covering
