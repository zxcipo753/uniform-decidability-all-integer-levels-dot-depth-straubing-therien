module

public import Covering.GridQuotient

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
namespace Data
open Projected Operation

variable {X Y Z : Type}

def nodeMax (f : X → ℕ) (a : Family X) := a.val.sup fun s => s.val.sup f

def treeMax (f : X → ℕ) : Tree (Family X) → ℕ
  | .node a l => max (nodeMax f a) ((l.map (treeMax f)).toFinset.sup id)

def width (f : X → ℕ) (P : Wood X) := P.sup fun t => max (vertices t) (treeMax f t)

def ColorData (M : Type) (c : Sizes) : ℕ → Type
  | 0 => M
  | n+1 => ColorData M c n × Fin (c n+1) × Wood (ColorData M c n)

def measure (M : Type) (c : Sizes) : (n : ℕ) → ColorData M c n → ℕ
  | 0,_ => 0
  | n+1,x => max (measure M c n x.1) (width (measure M c n) x.2.2)

def cutoff (M : Type) (c : Sizes) (n : ℕ) (F : Finset (Wood (ColorData M c n))) :=
  F.sup (width (measure M c n))

noncomputable section
def bag (f : X → Y) (a : Bag X) : Bag Y := by
  classical
  exact ⟨a.val.image f,Finset.image_nonempty.mpr a.property⟩

theorem bag_member {f : X → Y} {a : Bag X} {y} (h : y ∈ (bag f a).val) :
    ∃ x ∈ a.val, f x=y := by
  classical
  exact Finset.mem_image.mp h

def mapWood (f : X → Y) (P : Wood X) : Wood Y := by
  classical
  exact P.image (Codes.liftTree (bag (bag f)))

theorem bag_undo {f : X → Y} {g : Y → X} (h : Function.LeftInverse g f) :
    Function.LeftInverse (bag g) (bag f) := by
  classical
  intro x
  apply Subtype.ext
  simp [bag,Finset.image_image,show g ∘ f = id from funext h]

theorem wood_onto {f : X → Y} (h : Function.Surjective f) :
    Function.Surjective (mapWood f) := by
  classical
  choose g hg using h
  intro P
  refine ⟨mapWood g P,?_⟩
  have e : Codes.liftTree (bag (bag f)) ∘ Codes.liftTree (bag (bag g)) = id :=
    funext (Codes.undo (bag_undo (bag_undo hg)))
  simp [mapWood,Finset.image_image,e]

theorem mapped_piece {f : X → Y} {d : X → ℕ} (K : ℕ)
    {t : Tree (Family X)} (h : treeMax d t ≤ K)
    {u} (hu : u ∈ (Codes.liftTree (bag (bag f)) t).pieces) {a} (ha : a ∈ u.root.val)
    {y} (hy : y ∈ a.val) : ∃ x, f x=y ∧ d x ≤ K := by
  classical
  induction t using Tree.pieces_induction generalizing u with
  | _ b l _ ih =>
    rw [treeMax,max_le_iff,Finset.sup_le_iff] at h
    rw [Codes.liftTree,Tree.pieces] at hu
    rcases hu with rfl|m
    · rw [Tree.root] at ha
      obtain ⟨s,hs,rfl⟩ := bag_member ha
      obtain ⟨x,hx,rfl⟩ := bag_member hy
      exact ⟨x,rfl,Finset.sup_le_iff.mp (Finset.sup_le_iff.mp h.1 s hs) x hx⟩
    obtain ⟨_,mem,k⟩ := mem_iUnion₂.mp m
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact ih v hv (h.2 _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨v,hv,rfl⟩))) k ha


variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}
open Projected Operation
variable {J : Dictionary M c n} {L : J.PaintLaw}

theorem width_ok (R : Palette L) (K : ℕ)
    (f : X → J.Paint) (d : X → ℕ) (ok : ∀ x, d x ≤ K → R.kept (f x))
    (P : Wood X) (h : width d P ≤ K) : R.fitsGoal K (mapWood f P) := by
  classical
  have le := Finset.sup_le_iff.mp h
  constructor
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    rw [Codes.tree_size]
    exact (max_le_iff.mp (le _ hu)).1
  rintro y ⟨t,ht,u,hu,a,ha,hy⟩
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨x,rfl,k⟩ := mapped_piece K (max_le_iff.mp (le _ hv)).2 hu ha hy
  exact ok _ k

end
end Data
end Dictionary
end Grid
end Covering
