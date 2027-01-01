module

public import Covering.Unfold

@[expose] public section
open Set
namespace Covering
variable {W C : Type} [TopologicalSpace W]

abbrev Template (C : Type) := Tree (Set C)
abbrev Triple (C : Type) := Template C × Template C × Template C

/-- Record the three aligned trees together. Every required color must
be dominated by a product at its own node. -/
inductive Joined (prod : C → C → C → Prop) : Template C → Template C → Template C → Prop
  | node {A B D : Set C} (l : List (Triple C))
      (hne : A.Nonempty) (labels : ∀ a ∈ A, ∃ b ∈ B, ∃ d ∈ D, prod a b d)
      (kids : ∀ t ∈ l, Joined prod t.1 t.2.1 t.2.2) :
      Joined prod (.node A (l.map Prod.fst)) (.node B (l.map fun t => t.2.1))
        (.node D (l.map fun t => t.2.2))

def templateProduct (prod : C → C → C → Prop) (L K : Set (Template C)) : Set (Template C) :=
  {t | ∃ u ∈ L, ∃ v ∈ K, Joined prod t u v}

def P (R : Comparison W) (ok : W → C → Prop) (x : W) : Set (Template C) :=
  {t | satisfies R ok x t}

structure ColorLaws [Mul W] (ok : W → C → Prop) (prod : C → C → C → Prop) : Prop where
  mul : ∀ {x y a b d}, prod a b d → ok x b → ok y d → ok (x*y) a
  split : ∀ {x y a}, ok (x*y) a → ∃ b d, ok x b ∧ ok y d ∧ prod a b d

variable [Mul W] {R : Comparison W} {ok : W → C → Prop} {prod : C → C → C → Prop}
variable (law : ProductLaws R) (color : ColorLaws ok prod)
include law color

theorem template_mul {x y : W} {t u v : Template C} (join : Joined prod t u v)
    (hu : satisfies R ok x u) (hv : satisfies R ok y v) : satisfies R ok (x*y) t := by
  induction join generalizing x y with
  | node l hn hs _ ih =>
    rw [satisfies] at hu hv ⊢
    obtain ⟨_,p,hp,ha,hk⟩ := hu
    obtain ⟨_,q,hq,hb,hl⟩ := hv
    refine ⟨hn,p*q,law.mul hp hq,?_,?_⟩
    · intro a h
      obtain ⟨b,hb',d,hd,hm⟩ := hs a h
      obtain ⟨r,hr,hcr⟩ := ha b hb'
      obtain ⟨s,hs',hcs⟩ := hb d hd
      exact ⟨r*s,law.mul_same hr hs',color.mul hm hcr hcs⟩
    intro t ht
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact ih i hi (hk _ (List.mem_map.mpr ⟨i,hi,rfl⟩)) (hl _ (List.mem_map.mpr ⟨i,hi,rfl⟩))

variable [CompactSpace W] [ContinuousMul W]

theorem template_split (t : Template C) {x y : W} (ht : satisfies R ok (x*y) t) :
    ∃ u v, Joined prod t u v ∧ satisfies R ok x u ∧ satisfies R ok y v := by
  classical
  revert x y
  apply Tree.pieces_induction (P := fun t => ∀ {x y : W}, satisfies R ok (x*y) t →
    ∃ u v, Joined prod t u v ∧ satisfies R ok x u ∧ satisfies R ok y v) t
  intro A l _ ih x y h
  rw [satisfies] at h
  obtain ⟨hne,p,hp,hrep,hkids⟩ := h
  obtain ⟨a,b,ha,hb,hab,hcut⟩ := law.common_cut hp
  let B := {c | ∃ w, R.Same a w ∧ ok w c}
  let D := {c | ∃ w, R.Same b w ∧ ok w c}
  have labels : ∀ c ∈ A, ∃ i ∈ B, ∃ j ∈ D, prod c i j := by
    intro c hc
    obtain ⟨w,hw,hc'⟩ := hrep c hc
    obtain ⟨i,j,rfl,hi,hj⟩ := hcut w ⟨hw.2,hw.1⟩
    obtain ⟨d,e,hd,he,hm⟩ := color.split hc'
    exact ⟨d,⟨i,hi,hd⟩,e,⟨j,hj,he⟩,hm⟩
  obtain ⟨c,hc⟩ := hne
  obtain ⟨i,hi,j,hj,_⟩ := labels c hc
  have branches (s : {s // s ∈ l}) : ∃ u v, Joined prod s.val u v ∧
      satisfies R ok a u ∧ satisfies R ok b v := by
    have hs := hkids s.val s.property
    apply ih s.val s.property
    cases he : s.val with
    | node E k =>
      rw [he,satisfies] at hs
      rw [satisfies]
      obtain ⟨he,w,hw,hr⟩ := hs
      exact ⟨he,w,R.trans hab.1 hw,hr⟩
  choose u v info using branches
  let triples : List (Triple C) := l.attach.map fun s => (s.val,u s,v s)
  have key : triples.map Prod.fst = l := by simp [triples,Function.comp_def]
  have allKids (r : Triple C) (hr : r ∈ triples) :
      Joined prod r.1 r.2.1 r.2.2 ∧ satisfies R ok a r.2.1 ∧ satisfies R ok b r.2.2 := by
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact info s
  have join := Joined.node triples ⟨c,hc⟩ labels fun r hr => (allKids r hr).1
  rw [key] at join
  refine ⟨_,_,join,?_,?_⟩
  · rw [satisfies]
    refine ⟨⟨i,hi⟩,a,ha,fun _ h => h,?_⟩
    intro r hr
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
    exact (allKids s hs).2.1
  rw [satisfies]
  refine ⟨⟨j,hj⟩,b,hb,fun _ h => h,?_⟩
  intro r hr
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
  exact (allKids s hs).2.2

theorem P_product (x y : W) :
    P R ok (x*y) = templateProduct prod (P R ok x) (P R ok y) := by
  ext t
  constructor
  · intro h
    obtain ⟨u,v,join,hu,hv⟩ := template_split law color t (x := x) (y := y) h
    exact ⟨u,hu,v,hv,join⟩
  rintro ⟨u,hu,v,hv,join⟩
  exact template_mul law color join hu hv

end Covering
