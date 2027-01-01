module

public import Covering.Ideals
public import Covering.Forest

@[expose] public section
open Set
namespace Covering

variable {W : Type} [Monoid W] [TopologicalSpace W]

namespace Precision
variable (R : Precision W) (d : ℕ)

def relation : Setoid W where
  r := R.near d
  iseqv := ⟨R.refl d,fun h => R.symm h,fun a b => R.trans a b⟩

def Factor := Quotient (R.relation d)
def proj (x : W) : R.Factor d := Quotient.mk _ x

theorem proj_eq {x y : W} : R.proj d x=R.proj d y ↔ R.near d x y :=
  ⟨fun e => Quotient.exact e,fun h => Quotient.sound h⟩

theorem onto (c : R.Factor d) : ∃ x, R.proj d x=c := Quotient.exists_rep c

instance [CompactSpace W] : Finite (R.Factor d) := by
  classical
  obtain ⟨s,hs⟩ := (isCompact_univ (X := W)).elim_finite_subcover
    (fun x => {y | R.near d x y}) (R.opens d)
    (fun x _ => mem_iUnion.mpr ⟨x,R.refl _ _⟩)
  apply Finite.of_surjective (fun z : s => R.proj d z.val)
  intro c
  obtain ⟨x,rfl⟩ := R.onto d c
  obtain ⟨z,hz,h⟩ := mem_iUnion₂.mp (hs (mem_univ x))
  exact ⟨⟨z,hz⟩,(R.proj_eq d).mpr h⟩

def times (x y : R.Factor d) : R.Factor d :=
  Quotient.lift₂ (fun a b => R.proj d (a*b)) (fun _ _ _ _ h k =>
    (R.proj_eq d).mpr (R.mul h k)) x y

instance : Monoid (R.Factor d) where
  mul := R.times d
  one := R.proj d 1
  mul_assoc a b c := by
    obtain ⟨x,rfl⟩ := R.onto d a
    obtain ⟨y,rfl⟩ := R.onto d b
    obtain ⟨z,rfl⟩ := R.onto d c
    exact congrArg (R.proj d) (mul_assoc x y z)
  mul_one a := by
    obtain ⟨x,rfl⟩ := R.onto d a
    exact congrArg (R.proj d) (mul_one x)
  one_mul a := by
    obtain ⟨x,rfl⟩ := R.onto d a
    exact congrArg (R.proj d) (one_mul x)

variable {B D : Type} [Monoid B] [Monoid D]

def tag (x : (W × B) × D) := ((R.proj d x.1.1,x.1.2),x.2)

omit [Monoid B] [Monoid D] in
theorem tag_eq {x y : (W × B) × D} :
    R.tag d x=R.tag d y ↔ sameTag R d x.1 y.1 ∧ x.2=y.2 := by
  simp only [tag,Prod.mk.injEq,proj_eq,sameTag]

theorem tag_mul (x y : (W × B) × D) : R.tag d (x*y)=R.tag d x*R.tag d y := rfl

end Precision

theorem forest_mono (R : Precision W) {B D : Type} [Monoid B] [Monoid D] {d : ℕ}
    {F : W × B → D → Prop} {i j x e} (le : i ≤ j) (h : forest R d F i x e) :
    forest R d F j x e := by
  induction le with
  | refl => exact h
  | step _ ih => rw [forest]; exact Or.inl ih

end Covering
