module

public import Covering.Runs

@[expose] public section
open Set
namespace Covering

variable {T Q : Type} [Monoid T] [Monoid Q]

def plus (U : Set T) : Set T := {x | Plus (· ∈ U) x}

structure Scheme (T Q : Type) [Monoid T] [Monoid Q] where
  tag : T → Q
  hom : ∀ x y, tag (x*y)=tag x*tag y
  good : Set T → Prop
  sub : ∀ {U V}, good V → U ⊆ V → good U
  union : ∀ {U V}, good U → good V → good (U ∪ V)
  mul : ∀ {U V}, good U → good V → good (setMul U V)
  repeatable : ∀ {U}, good U → (∀ x ∈ U, ∀ y ∈ U, tag x * tag y=tag x ∧ tag x=tag y) →
    good (plus U)

namespace Scheme
variable (S : Scheme T Q)

/-- The internal states of a nonempty walk lie in I. -/
inductive Walk (A : Set T) (I : Set Q) : Q → Q → T → Prop
  | edge {p x} (hx : x ∈ A) : Walk A I p (p*S.tag x) x
  | cons {p r x y} (hx : x ∈ A) (hp : p*S.tag x ∈ I)
      (hy : Walk A I (p*S.tag x) r y) : Walk A I p r (x*y)

def paths (A : Set T) (I : Set Q) (p q : Q) : Set T := {x | S.Walk A I p q x}

variable {S} {A : Set T} {I : Set Q} {p q k : Q} {x : T}

theorem endpoint (h : S.Walk A I p q x) : p*S.tag x=q := by
  induction h with
  | edge => rfl
  | cons _ _ _ ih => rwa [S.hom,← mul_assoc]

theorem walk_in {U : Set Q} (closed : ∀ i ∈ U, ∀ j ∈ U, i*j ∈ U)
    (ha : ∀ x ∈ A, S.tag x ∈ U) (h : S.Walk A I p q x) : S.tag x ∈ U := by
  induction h with
  | edge hx => exact ha _ hx
  | cons hx _ _ ih => rw [S.hom]; exact closed _ (ha _ hx) _ ih

theorem eliminate (h : S.Walk A (insert k I) p q x) :
    x ∈ S.paths A I p q ∪ setMul (S.paths A I p k)
      (S.paths A I k q ∪ setMul (plus (S.paths A I k k)) (S.paths A I k q)) := by
  induction h with
  | edge hx => exact Or.inl (.edge hx)
  | @cons p r x y hx hp _ ih =>
    rcases hp with e|hp
    · rw [e] at ih
      right
      refine ⟨x,?_,y,?_,rfl⟩
      · exact e ▸ (Walk.edge hx : S.Walk A I p (p*S.tag x) x)
      rcases ih with hy|⟨a,ha,b,hb,rfl⟩
      · exact Or.inl hy
      right
      rcases hb with hb|⟨i,hi,j,hj,rfl⟩
      · exact ⟨a,.one ha,b,hb,rfl⟩
      exact ⟨a*i,.cons ha hi,j,hj,mul_assoc _ _ _⟩
    rcases ih with hy|⟨a,ha,b,hb,rfl⟩
    · exact Or.inl (.cons hx hp hy)
    exact Or.inr ⟨x*a,.cons hx hp ha,b,hb,mul_assoc _ _ _⟩

def onto (U : Set Q) (p : Q) := ∀ q ∈ U, ∃ r ∈ U, p*r=q

theorem cancel_state [Finite Q] {U : Set Q} (closed : ∀ i ∈ U, ∀ j ∈ U, i*j ∈ U)
    (hp : p ∈ U) (ho : onto U p) {a b : Q} (ha : a ∈ U) (hb : b ∈ U)
    (h : p*a=p*b) : a=b := by
  let f (z : U) : U := ⟨p*z.val,closed _ hp _ z.property⟩
  have sur : Function.Surjective f := by
    intro z
    obtain ⟨i,hi,e⟩ := ho _ z.property
    exact ⟨⟨i,hi⟩,Subtype.ext e⟩
  exact congrArg (fun z : U => z.val)
    (Finite.injective_iff_surjective.mpr sur (a₁ := ⟨a,ha⟩) (a₂ := ⟨b,hb⟩) (Subtype.ext h))

theorem path_bound [Finite Q] {U : Set Q} (closed : ∀ i ∈ U, ∀ j ∈ U, i*j ∈ U)
    (ha : ∀ x ∈ A, S.tag x ∈ U) (hg : S.good A)
    (states : ∀ z ∈ I, z ∈ U ∧ onto U z) (p q : Q) : S.good (S.paths A I p q) := by
  classical
  have fin := Set.toFinite I
  induction I, fin using Set.Finite.induction_on generalizing p q with
  | empty =>
    apply S.sub hg
    intro x hx
    cases (show S.Walk A ∅ p q x from hx) with
    | edge h => exact h
    | cons _ hp _ => exact hp.elim
  | @insert k I _ _ ih =>
    obtain ⟨hk,honto⟩ := states k (mem_insert _ _)
    have h := ih (fun i hi => states i (mem_insert_of_mem _ hi))
    have loops : S.good (plus (S.paths A I k k)) := by
      apply S.repeatable (h k k)
      intro x hx y hy
      have hx' : S.Walk A I k k x := hx
      have hy' : S.Walk A I k k y := hy
      have a := walk_in closed ha hx'
      have b := walk_in closed ha hy'
      exact ⟨cancel_state closed hk honto (closed _ a _ b) a
        (by rw [← mul_assoc,endpoint hx',endpoint hy']),
        cancel_state closed hk honto a b ((endpoint hx').trans (endpoint hy').symm)⟩
    exact S.sub (S.union (h p q) (S.mul (h p k) (S.union (h k q) (S.mul loops (h k q)))))
      (fun _ hx => eliminate hx)

theorem group_case [Finite Q] {U : Set Q} (closed : ∀ i ∈ U, ∀ j ∈ U, i*j ∈ U)
    (ha : ∀ x ∈ A, S.tag x ∈ U) (hg : S.good A)
    (ho : ∀ x ∈ A, onto U (S.tag x)) : S.good (plus A) := by
  classical
  let I := {p | p ∈ U ∧ onto U p}
  have paths_good : ∀ J : Set (Q × Q),
      S.good (⋃ z ∈ J, S.paths A I z.1 z.2) := by
    intro J
    have fin := Set.toFinite J
    induction J, fin using Set.Finite.induction_on with
    | empty => simpa using S.sub hg (empty_subset A)
    | @insert z J _ _ ih =>
      rw [biUnion_insert]
      exact S.union (path_bound closed ha hg (fun _ h => h) _ _) ih
  apply S.sub (paths_good univ)
  intro x hx
  have walk (z : T) (h : Plus (· ∈ A) z) (p : Q) (hp : p ∈ I) :
      ∃ q, S.Walk A I p q z := by
    induction h generalizing p with
    | one h => exact ⟨_,.edge h⟩
    | @cons i j h _ ih =>
      have hi : p*S.tag i ∈ I := by
        refine ⟨closed _ hp.1 _ (ha _ h),?_⟩
        intro q hq
        obtain ⟨a,h₁,e₁⟩ := hp.2 q hq
        obtain ⟨b,h₂,e₂⟩ := ho i h a h₁
        exact ⟨b,h₂,by rw [mul_assoc,e₂,e₁]⟩
      obtain ⟨q,hq⟩ := ih _ hi
      exact ⟨q,.cons h hi hq⟩
  have ne : A.Nonempty := by
    cases (show Plus (· ∈ A) x from hx) with
    | one h | cons h _ => exact ⟨_,h⟩
  obtain ⟨i,hi⟩ := ne
  obtain ⟨q,hq⟩ := walk x hx (S.tag i) ⟨ha i hi,ho i hi⟩
  exact mem_iUnion₂.mpr ⟨(S.tag i,q),mem_univ _,hq⟩

end Scheme
end Covering
