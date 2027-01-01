module

public import Covering.Controls

@[expose] public section
namespace Covering

variable {T : Type} [Monoid T] {A B C D E : T → Prop}

inductive Plus (A : T → Prop) : T → Prop
  | one {x} : A x → Plus A x
  | cons {x y} : A x → Plus A y → Plus A (x*y)

namespace Plus

theorem append {x y : T} (h : Plus A x) (k : Plus A y) : Plus A (x*y) := by
  induction h with
  | one a => exact .cons a k
  | cons a _ ih => rw [mul_assoc]; exact .cons a ih

theorem bind {x : T} (h : Plus A x) (f : ∀ i, A i → Plus B i) : Plus B x := by
  induction h with
  | one a => exact f _ a
  | cons a _ ih => exact (f _ a).append ih

theorem map {x : T} (h : Plus A x) (f : ∀ i, A i → B i) : Plus B x :=
  h.bind fun i hi => .one (f i hi)

theorem ends {t : T} (h : Plus A t) :
    A t ∨ ∃ y z, Plus A y ∧ A z ∧ t=y*z := by
  induction h with
  | one a => exact Or.inl a
  | @cons x y a hy ih =>
    right
    rcases ih with h|⟨u,v,hu,hv,rfl⟩
    · exact ⟨x,y,.one a,h,rfl⟩
    exact ⟨x*u,v,.cons a hu,hv,(mul_assoc _ _ _).symm⟩

theorem three {t : T} (h : Plus A t) :
    A t ∨ (∃ x y, A x ∧ A y ∧ t=x*y) ∨
    ∃ x y z, A x ∧ Plus A y ∧ A z ∧ t=x*y*z := by
  cases h with
  | one a => exact Or.inl a
  | cons a h =>
    rcases h.ends with b|⟨y,z,hy,hz,rfl⟩
    · exact Or.inr (Or.inl ⟨_,_,a,b,rfl⟩)
    exact Or.inr (Or.inr ⟨_,_,_,a,hy,hz,(mul_assoc _ _ _).symm⟩)

end Plus

/-- Scan a product from the right, retaining a possibly unfinished
leading run and at most one boundary replacement. -/
def Headed (D E : T → Prop) (x : T) :=
  D x ∨ ∃ i j, D i ∧ Plus E j ∧ x=i*j

def Parsed (A D E : T → Prop) (x : T) :=
  Plus A x ∨ Headed D E x ∨ ∃ a b, Plus A a ∧ Headed D E b ∧ x=a*b

theorem finish_head (de : ∀ i, D i → E i) {x} (h : Headed D E x) : Plus E x := by
  rcases h with hd|⟨i,j,hi,hj,rfl⟩
  · exact .one (de _ hd)
  exact .cons (de _ hi) hj

theorem pack_runs
    (collapse : ∀ x, Plus A x → C x ∨ B x)
    (bd : ∀ i, B i → D i) (de : ∀ i, D i → E i)
    (bc : ∀ i j, B i → C j → D (i*j))
    (cd : ∀ i j, C i → D j → E (i*j))
    {x : T} (h : Plus (fun t => A t ∨ Plus B t) x) :
    C x ∨ Plus E x := by
  have finish {i j} (a : Plus A i) (b : Headed D E j) : Plus E (i*j) := by
    rcases collapse i a with c|e
    · rcases b with d|⟨u,v,hu,hv,rfl⟩
      · exact .one (cd _ _ c d)
      rw [← mul_assoc]
      exact .cons (cd _ _ c hu) hv
    exact .cons (de _ (bd _ e)) (finish_head de b)
  have flat : Plus (fun t => A t ∨ B t) x := h.bind fun _ ht => ht.elim
    (fun a => .one (Or.inl a)) (fun b => b.map fun _ k => Or.inr k)
  have parsed : Parsed A D E x := by
    clear h
    induction flat with
    | one h =>
      rcases h with a|b
      · exact Or.inl (.one a)
      exact Or.inr (Or.inl (Or.inl (bd _ b)))
    | @cons i j h _ ih =>
      rcases h with a|b
      · rcases ih with p|q|⟨u,v,hu,hv,rfl⟩
        · exact Or.inl (.cons a p)
        · exact Or.inr (Or.inr ⟨_,_,.one a,q,rfl⟩)
        exact Or.inr (Or.inr ⟨_,_,.cons a hu,hv,(mul_assoc _ _ _).symm⟩)
      right
      left
      rcases ih with p|q|⟨u,v,hu,hv,rfl⟩
      · rcases collapse _ p with c|b'
        · exact Or.inl (bc _ _ b c)
        exact Or.inr ⟨_,_,bd _ b,.one (de _ (bd _ b')),rfl⟩
      · exact Or.inr ⟨_,_,bd _ b,finish_head de q,rfl⟩
      exact Or.inr ⟨_,_,bd _ b,finish hu hv,rfl⟩
  rcases parsed with a|h|⟨i,j,u,v,rfl⟩
  · exact (collapse _ a).imp_right fun b => .one (de _ (bd _ b))
  · exact Or.inr (finish_head de h)
  exact Or.inr (finish u v)

end Covering
