module

public import Covering.GridConstruction

@[expose] public section
open Set
namespace Covering
namespace Presentation
namespace Projected
open Operation
open Codes
namespace Effective

variable {X Y B C : Type}

theorem weak_step {p : B → C → Prop} {a b l k} :
    Weak p (.node a l) (.node b k) ↔
      (p a b ∧ ∀ t ∈ l, Weak p t (.node b k)) ∨
      ∃ u ∈ k, Weak p (.node a l) u := by
  constructor
  · intro h
    cases h with
    | hit m e => exact .inl ⟨m,e⟩
    | skip g e => exact .inr ⟨_,g,e⟩
  exact fun h => h.elim (fun g => .hit g.1 g.2) fun ⟨_,m,e⟩ => .skip m e

def exListD (g : X → Y) (l : List X) (q : Y → Prop)
    (d : ∀ x ∈ l, Decidable (q (g x))) : Decidable (∃ x ∈ l.map g, q x) := by
  letI : DecidablePred (fun x : {x // x ∈ l} => q (g x.val)) := fun x => d x x.property
  exact decidable_of_iff (∃ x ∈ l.attach, q (g x.val)) (by simp)

def weakD (f : X → B) (g : Y → C) (p : B → C → Prop)
    (d : ∀ x y, Decidable (p (f x) (g y))) :
    ∀ t u, Decidable (Weak p (liftTree f t) (liftTree g u))
  | .node a l,.node b k => by
    rw [liftTree,liftTree,weak_step]
    letI := d a b
    letI := inListD (liftTree f) l (fun t => Weak p t (.node (g b) (k.map (liftTree g))))
      (fun t _ => by simpa only [liftTree] using weakD f g p d t (.node b k))
    letI := exListD (liftTree g) k (fun u => Weak p (.node (f a) (l.map (liftTree f))) u)
      (fun u _ => by simpa only [liftTree] using weakD f g p d (.node a l) u)
    infer_instance
termination_by t u => sizeOf t + sizeOf u
decreasing_by
  all_goals
    have := List.sizeOf_lt_of_mem (by assumption : _ ∈ _)
    simp only [Tree.node.sizeOf_spec]
    omega

theorem sets_bij [Finite X] {f : X → Y} (h : Function.Bijective f) :
    Function.Bijective (sets f) := ⟨sets_inj h.1,sets_onto h.2⟩

theorem nonempty (f : X → Y) (s : Finset X) : (sets f s).Nonempty ↔ s.Nonempty :=
  Set.image_nonempty.trans Finset.coe_nonempty

structure Layout (Z : Type) [PartialOrder Z] (prod : Z → Z → Z → Prop) where
  Code : Type
  enum : Fintype Code
  eq : DecidableEq Code
  read : Code → Z
  bij : Function.Bijective read
  le : ∀ i j, Decidable (read i ≤ read j)
  mul : ∀ i j k, Decidable (prod (read i) (read j) (read k))

attribute [instance] Layout.enum Layout.eq
variable {Z : Type} [PartialOrder Z] {prod : Z → Z → Z → Prop} (L : Layout Z prod)

abbrev Marks := Finset (Finset L.Code)
def mark := sets (sets L.read)
def view := liftTree (mark L)

theorem bij_view : Function.Bijective (view L) :=
  tree_bij (sets_bij (sets_bij L.bij))

instance properD (s : Marks L) : Decidable (proper (mark L s)) := by
  unfold proper mark
  simp only [all_mem,nonempty]
  infer_instance

instance comparesD (s t : Marks L) : Decidable (compares (mark L s) (mark L t)) := by
  unfold compares
  letI := properD L s
  letI := L.le
  unfold mark at *
  simp only [all_mem,ex_mem]
  infer_instance

instance pairingD (a b d : Finset L.Code) :
    Decidable (pairSet prod (sets L.read a) (sets L.read b) (sets L.read d)) := by
  unfold pairSet
  letI := L.mul
  simp only [nonempty,all_mem,ex_mem]
  infer_instance

def combine {Z : Type} (p : Z → Z → Z → Prop) (a b c : Set Z) :=
  a.Nonempty ∧ ∀ i ∈ a, ∃ j ∈ b, ∃ k ∈ c, p i j k

theorem joined {p : X → X → X → Prop} {t u v : Template X} :
    Joined p t u v ↔ Aligned (combine p) t u v := by
  constructor
  · intro h
    induction h with
    | node l a b _ ih => exact .node l ⟨a,b⟩ ih
  intro h
  induction h with
  | node l a _ ih => exact .node l a.1 a.2 ih

instance combinedD (a b d : Marks L) :
    Decidable (combine (pairSet prod) (mark L a) (mark L b) (mark L d)) := by
  unfold combine mark
  simp only [nonempty,all_mem,ex_mem]
  infer_instance

instance joinD (x y z : Tree (Marks L)) :
    Decidable (Joined (pairSet prod) (view L x) (view L y) (view L z)) :=
  by
    rw [joined]
    exact alignD (mark L) (combine (pairSet prod)) (combinedD L) x y z

end Effective
end Projected
end Presentation
end Covering
