module

public import Covering.FreeWords

@[expose] public section
open Set
namespace Covering
namespace Free
variable {A : Type} [Finite A]

abbrev Lang (A : Type) := Set (Word A)

def mark (U : Lang A) (a : A) (V : Lang A) : Lang A :=
  {w | ∃ x ∈ U, ∃ y ∈ V, x*word [a]*y=w}

omit [Finite A] in
theorem mark_eq (U V : Lang A) (a : A) :
    mark U a V = setMul (setMul U {word [a]}) V := by
  ext w
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨_,⟨x,hx,_,rfl,rfl⟩,y,hy,rfl⟩
  rintro ⟨_,⟨x,hx,_,rfl,rfl⟩,y,hy,rfl⟩
  exact ⟨x,hx,y,hy,rfl⟩

omit [Finite A] in
theorem mark_assoc (U V T : Lang A) (a b : A) :
    mark (mark U a V) b T = mark U a (mark V b T) := by
  ext w
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,z,hz,rfl⟩
    exact ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,by simp only [mul_assoc]⟩
  rintro ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,y,hy,rfl⟩,z,hz,by simp only [mul_assoc]⟩

theorem mul_clopen {U V : Lang A} (hu : IsClopen U) (hv : IsClopen V) :
    IsClopen (setMul U V) := by
  have eq : setMul U V = (fun p : Word A × Word A => p.1*p.2) '' (U ×ˢ V) := by
    ext z
    exact ⟨fun ⟨x,hx,y,hy,e⟩ => ⟨(x,y),⟨hx,hy⟩,e⟩,
      fun ⟨⟨x,y⟩,⟨hx,hy⟩,e⟩ => ⟨x,hx,y,hy,e⟩⟩
  rw [eq]
  exact ⟨((hu.isClosed.isCompact.prod hv.isClosed.isCompact).image
    (continuous_fst.mul continuous_snd)).isClosed,open_mul _ (hu.isOpen.prod hv.isOpen)⟩

theorem letter_cut (a : A) {x y : Word A} (h : x*y=word [a]) :
    (x=1 ∧ y=word [a]) ∨ (x=word [a] ∧ y=1) := by
  obtain ⟨i,j,hij,rfl,rfl⟩ := (words A).finite_cut h
  cases i with
  | nil =>
    rw [List.nil_append] at hij
    subst j
    exact Or.inl ⟨rfl,rfl⟩
  | cons b l =>
    simp only [List.cons_append,List.cons.injEq,List.append_eq_nil_iff] at hij
    obtain ⟨rfl,rfl,rfl⟩ := hij
    exact Or.inr ⟨rfl,rfl⟩

theorem marked_cut {x y i j : Word A} {a : A} (he : x*y=i*word [a]*j) :
    (∃ z, i=x*z ∧ y=z*word [a]*j) ∨ (∃ z, x=i*word [a]*z ∧ j=z*y) := by
  obtain ⟨u,h|⟨h,k⟩⟩ := (words A).equidivisible he
  · exact Or.inr ⟨u,h⟩
  obtain ⟨v,⟨hv,hu⟩|⟨hv,ha⟩⟩ := (words A).equidivisible h
  · exact Or.inl ⟨v,hv,by rw [k,hu]⟩
  rcases letter_cut a ha.symm with ⟨l,r⟩|⟨l,r⟩
  · exact Or.inl ⟨1,by simp [hv,l],by rw [k,r,one_mul]⟩
  exact Or.inr ⟨1,by rw [hv,l,mul_one],by simp [k,r]⟩

structure Gap (B : Tests (Word A)) : Prop where
  top : univ ∈ B.sets
  inter : ∀ {U V}, U ∈ B.sets → V ∈ B.sets → U ∩ V ∈ B.sets
  split : ∀ {U x y}, U ∈ B.sets → x*y ∈ U →
    ∃ P ∈ B.sets, ∃ Q ∈ B.sets, x ∈ P ∧ y ∈ Q ∧ setMul P Q ⊆ U

inductive Monomial (B : Tests (Word A)) : Lang A → Prop
  | gap {U} : U ∈ B.sets → Monomial B U
  | step {U V} (a : A) : U ∈ B.sets → Monomial B V → Monomial B (mark U a V)

namespace Monomial
variable {B : Tests (Word A)} {U V : Lang A}

theorem clopen (h : Monomial B U) : IsClopen U := by
  induction h with
  | gap h => exact B.clopen _ h
  | step a h _ ih =>
    rw [mark_eq]
    exact mul_clopen (mul_clopen (B.clopen _ h) ⟨isClosed_singleton,isolated _⟩) ih

omit [Finite A] in
theorem join (hu : Monomial B U) (a : A) (hv : Monomial B V) : Monomial B (mark U a V) := by
  induction hu with
  | gap h => exact .step a h hv
  | step b h _ ih =>
    rw [mark_assoc]
    exact .step b h ih

variable (g : Gap B)
include g

theorem split (h : Monomial B U) {x y : Word A} (hx : x*y ∈ U) :
    ∃ P Q, Monomial B P ∧ Monomial B Q ∧ x ∈ P ∧ y ∈ Q ∧ setMul P Q ⊆ U := by
  induction h generalizing x y with
  | gap h =>
    obtain ⟨P,hp,Q,hq,r⟩ := g.split h hx
    exact ⟨P,Q,.gap hp,.gap hq,r⟩
  | @step G T a hg ht ih =>
    obtain ⟨i,hi,j,hj,e⟩ := hx
    rcases marked_cut e.symm with ⟨z,rfl,rfl⟩|⟨z,rfl,rfl⟩
    · obtain ⟨P,hp,Q,hq,ha,hb,sub⟩ := g.split hg hi
      refine ⟨P,mark Q a T,.gap hp,.step a hq ht,ha,⟨z,hb,j,hj,rfl⟩,?_⟩
      rintro _ ⟨l,hl,_,⟨m,hm,n,hn,rfl⟩,rfl⟩
      exact ⟨l*m,sub ⟨l,hl,m,hm,rfl⟩,n,hn,by simp only [mul_assoc]⟩
    obtain ⟨P,Q,hp,hq,ha,hb,sub⟩ := ih hj
    refine ⟨mark G a P,Q,.step a hg hp,hq,⟨i,hi,z,ha,rfl⟩,hb,?_⟩
    rintro _ ⟨_,⟨l,hl,m,hm,rfl⟩,n,hn,rfl⟩
    exact ⟨l,hl,m*n,sub ⟨m,hm,n,hn,rfl⟩,(mul_assoc _ _ _).symm⟩

theorem split_mark (h : Monomial B U) {x y : Word A} {a : A} (hx : x*word [a]*y ∈ U) :
    ∃ P Q, Monomial B P ∧ Monomial B Q ∧ x ∈ P ∧ y ∈ Q ∧ mark P a Q ⊆ U := by
  obtain ⟨T,Q,ht,hq,hx',hy,hsub⟩ := split g h hx
  obtain ⟨P,G,hp,_,hx,ha,k⟩ := split g ht hx'
  refine ⟨P,Q,hp,hq,hx,hy,?_⟩
  rintro _ ⟨l,hl,r,hr,rfl⟩
  exact hsub ⟨_,k ⟨l,hl,_,ha,rfl⟩,r,hr,rfl⟩

omit [Finite A] in
theorem inter_gap (h : Monomial B U) {x} (hx : x ∈ U) (hv : V ∈ B.sets) (hy : x ∈ V) :
    ∃ L, Monomial B L ∧ x ∈ L ∧ L ⊆ U ∩ V := by
  induction h generalizing x V with
  | gap h => exact ⟨_,.gap (g.inter h hv),⟨hx,hy⟩,Subset.rfl⟩
  | step a h _ ih =>
    obtain ⟨i,hi,j,hj,rfl⟩ := hx
    obtain ⟨T,ht,Q,hq,ht',hy',hsub⟩ := g.split hv hy
    obtain ⟨P,hp,_,_,hp',ha,hk⟩ := g.split ht ht'
    obtain ⟨L,hl,hj',hs⟩ := ih hj hq hy'
    refine ⟨_,.step a (g.inter h hp) hl,⟨i,⟨hi,hp'⟩,j,hj',rfl⟩,?_⟩
    rintro _ ⟨l,⟨h₁,h₂⟩,r,hr,rfl⟩
    exact ⟨⟨l,h₁,r,(hs hr).1,rfl⟩,hsub ⟨_,hk ⟨l,h₂,_,ha,rfl⟩,r,(hs hr).2,rfl⟩⟩

theorem intersect (h : Monomial B U) (k : Monomial B V) {x} (hx : x ∈ U) (hy : x ∈ V) :
    ∃ L, Monomial B L ∧ x ∈ L ∧ L ⊆ U ∩ V := by
  induction h generalizing x V with
  | gap h =>
    rw [inter_comm]
    exact inter_gap g k hy h hx
  | step a h _ ih =>
    obtain ⟨i,hi,j,hj,rfl⟩ := hx
    obtain ⟨P,Q,hp,hq,hp',hq',hs⟩ := split_mark g k hy
    obtain ⟨L,hl,hi',hu⟩ := inter_gap g hp hp' h hi
    obtain ⟨N,hn,hj',hv⟩ := ih hq hj hq'
    refine ⟨_,hl.join a hn,⟨i,hi',j,hj',rfl⟩,?_⟩
    rintro _ ⟨l,ha,r,hb,rfl⟩
    exact ⟨⟨l,(hu ha).2,r,(hv hb).1,rfl⟩,hs ⟨l,(hu ha).1,r,(hv hb).2,rfl⟩⟩

end Monomial
end Free
end Covering
