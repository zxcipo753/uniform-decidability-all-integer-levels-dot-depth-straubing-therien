module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Computability.DFA
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.List.Infix
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.WellFoundedSet
public import Mathlib.Order.Zorn
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Sequences

@[expose] public section
section   open Set   namespace Covering
variable {W V : Type} [TopologicalSpace W] [TopologicalSpace V]
theorem closed_all {I : Sort*} {p : I → W → Prop} (h : ∀ i, IsClosed {x | p i x}) :
    IsClosed {x | ∀ i, p i x} := by
  rw [show {x | ∀ i, p i x} = ⋂ i,{x | p i x} by ext; simp]
  exact isClosed_iInter h
structure Comparison (W : Type) [TopologicalSpace W] where
  rel : W → W → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  closed : IsClosed {z : W × W | rel z.1 z.2}
namespace Comparison
variable (R : Comparison W)
def Same (x y : W) := R.rel x y ∧ R.rel y x
theorem closed_rel {f g : V → W} (hf : Continuous f) (hg : Continuous g) :
    IsClosed {x | R.rel (f x) (g x)} :=
  R.closed.preimage (hf.prodMk hg)
def pair : Comparison (W × W) where
  rel x y := R.rel x.1 y.1 ∧ R.rel x.2 y.2
  refl _ := ⟨R.refl _, R.refl _⟩
  trans a b := ⟨R.trans a.1 b.1,R.trans a.2 b.2⟩
  closed := (R.closed_rel (continuous_fst.fst) (continuous_snd.fst)).inter
    (R.closed_rel (continuous_fst.snd) (continuous_snd.snd))
end Comparison   end Covering   end   section   open Set   namespace Covering
variable {W M : Type} [TopologicalSpace W]
def Pointlike (R : Comparison W) (μ : W → M) (S : Set M) : Prop :=
  ∃ u : W, ∀ s ∈ S, ∃ v, μ v = s ∧ R.Same u v
namespace Comparison
variable (R : Comparison W) (μ : W → M)
def spells (x : W) : List M → Prop
  | [] => True
  | s :: l => ∃ y, R.rel x y ∧ μ y = s ∧ spells y l
end Comparison   end Covering   end   section   open Set   namespace Covering
variable {W A : Type} [TopologicalSpace W]
structure Tests (W : Type) [TopologicalSpace W] where
  sets : Set (Set W)
  clopen : ∀ U ∈ sets, IsClopen U
namespace Tests
variable (T : Tests W)
def compare : Comparison W where
  rel x y := ∀ U ∈ T.sets, x ∈ U → y ∈ U
  refl _ := fun _ _ => id
  trans h k := fun U hu a => k U hu (h U hu a)
  closed :=
    closed_all fun U => closed_all fun h =>
      Eq.mpr
        (congrArg IsClosed
          (Set.ext fun _ => imp_iff_not_or :
            {p : W × W | p.1 ∈ U → p.2 ∈ U} = Prod.fst ⁻¹' Uᶜ ∪ Prod.snd ⁻¹' U))
        (((T.clopen U h).isOpen.isClosed_compl.preimage continuous_fst).union
          ((T.clopen U h).isClosed.preimage continuous_snd))
end Tests   end Covering   end   section   open Set   namespace Covering
variable {W A M J : Type} [TopologicalSpace W]
namespace Tests
variable (T : Tests W)
inductive Boolean : Set W → Prop where
  | top : Boolean univ
  | test {U} : U ∈ T.sets → Boolean U
  | inter {U V} : Boolean U → Boolean V → Boolean (U ∩ V)
  | compl {U} : Boolean U → Boolean Uᶜ
theorem bool_clopen {U : Set W} (h : T.Boolean U) : IsClopen U := by
  induction h with
  | top => exact isClopen_univ
  | test h => exact T.clopen _ h
  | inter _ _ a b => exact a.inter b
  | compl _ a => exact a.compl
end Tests   end Covering   end   section   open Set   namespace Covering
inductive Tree (C : Type) where
  | node (label : C) (children : List (Tree C))
structure Frame (W C : Type) where
  rel : W → W → Prop
  refl : ∀ x, rel x x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z
  allows : W → C → Prop
def preorderFrame (W C : Type) [Preorder W] (allows : W → C → Prop) : Frame W C :=
  ⟨(· ≤ ·),le_refl,le_trans,allows⟩
variable {W V C : Type}
namespace Frame
variable (F : Frame W C)
def above (x : W) : Tree C → Prop
  | .node a l => ∃ y, F.rel x y ∧ F.allows y a ∧ ∀ (t : Tree C) (_ht : t ∈ l), above y t
termination_by t => sizeOf t
decreasing_by
  exact Nat.lt_of_lt_of_eq
    (Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem _ht) (Nat.le_add_left _ _))
    (Tree.node.sizeOf_spec a l).symm
def accepts (t : Tree C) : Prop := ∃ x, F.above x t
end Frame   namespace Tree
def root : Tree C → C | node a _ => a
def kids : Tree C → List (Tree C) | node _ l => l
def weaker (s t : Tree C) : Prop :=
  ∀ (V : Type) (G : Frame V C) (x : V), G.above x t → G.above x s
instance : IsPreorder (Tree C) weaker where
  refl _ := fun _ _ _ h => h
  trans _ _ _ h k := fun V G x a => h V G x (k V G x a)
theorem kids_smaller {s t : Tree C} (h : s ∈ t.kids) : sizeOf s < sizeOf t :=
  @Tree.casesOn C (fun x => s ∈ x.kids → sizeOf s < sizeOf x) t
    (fun a l hl =>
      Nat.lt_of_lt_of_eq
        (Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem hl) (Nat.le_add_left _ _))
        (Tree.node.sizeOf_spec a l).symm)
    h
open Set.PartiallyWellOrderedOn
theorem finite_basis [Finite C] (S : Set (Tree C)) :
    ∃ B : Set (Tree C), B.Finite ∧ B ⊆ S ∧ ∀ t ∈ S, ∃ s ∈ B, weaker s t := by sorry
def pieces : Tree C → Set (Tree C)
  | node a l => insert (.node a l) (Set.iUnion fun t => Set.iUnion fun (_ht : t ∈ (l : List (Tree C))) => pieces t)
termination_by t => sizeOf t
decreasing_by exact kids_smaller (t := node a l) _ht
theorem pieces_induction {P : Tree C → Prop} (t : Tree C)
    (h : ∀ a l, node a l ∈ t.pieces → (∀ s ∈ l, P s) → P (node a l)) : P t := by
  cases he : t with
  | node a l =>
    rw [he] at h
    apply h a l (by rw [pieces]; exact mem_insert _ _)
    intro u hu
    exact pieces_induction u fun b k hm => h b k (by
      rw [pieces]
      exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨u,hu,hm⟩))
termination_by sizeOf t
decreasing_by subst t; exact kids_smaller (t := node a l) hu
end Tree   end Covering   end   section   open Set   namespace Covering
variable {M X A W C : Type}
def vertices (t : Tree C) : ℕ :=
  match (), t with
  | (), .node _ l => 1 + (l.map vertices).sum
def everywhere (p : C → Prop) (t : Tree C) : Prop :=
  match (), (), t with
  | (), (), .node a l => p a ∧ ∀ t ∈ l, everywhere p t
end Covering   end   section   open Set   namespace Covering
variable {W B D : Type} [TopologicalSpace W] [Monoid W] [Monoid B]
structure Algebra (D : Type) where
  carrier : Set D
  mul : D → D → D
variable [PartialOrder D]
structure Saturated (J : Algebra D) (T : W → B → D → Prop) : Prop where
  closed : ∀ b d, IsClosed {w | T w b d}
  mul : ∀ {x y b c e f}, T x b e → T y c f → T (x*y) (b*c) (J.mul e f)
  down : ∀ {x b e f}, T x b e → f ∈ J.carrier → f ≤ e → T x b f
def satHull (J : Algebra D) (F : W → B → D → Prop) (x : W) (b : B) (d : D) :=
  ∀ T : W → B → D → Prop, Saturated J T → (∀ u c e, F u c e → T u c e) → T x b d
def stages (J : Algebra D) (F : W → B → Prop) (P : W → D) : ℕ → W → B → D → Prop
  | 0 => satHull J (fun w b d => F w b ∧ d ∈ J.carrier ∧ d ≤ P w)
  | n+1 => satHull J (fun w b d => stages J F P n w b d ∨
      (w*w=w ∧ b*b=b ∧ ∃ e, stages J F P n w b e ∧ J.mul e e=e ∧ d=J.mul (J.mul e (P w)) e))
section
variable [Monoid D]
def fullAlgebra (D : Type) [Monoid D] : Algebra D := ⟨univ,(· * ·)⟩
end   end Covering   end   section   open Set Filter Topology   namespace Covering
variable {A B M W : Type}
theorem finite_lists (U : Set A) (hu : U.Finite) (n : ℕ) :
    {l : List A | l.length ≤ n ∧ ∀ i ∈ l, i ∈ U}.Finite := by
  induction n with
  | zero =>
    exact (finite_singleton []).subset fun l hl =>
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl.1)
  | succ n ih =>
    refine (((hu.prod ih).image (fun p => p.1::p.2)).insert []).subset ?_
    rintro (_|⟨a,l⟩) h
    · exact mem_insert _ _
    have e : l.length + 1 ≤ n+1 := h.1
    exact mem_insert_of_mem _ ⟨(a,l),⟨h.2 a List.mem_cons_self,Nat.le_of_succ_le_succ e,
      fun i hi => h.2 i (List.mem_cons_of_mem _ hi)⟩,rfl⟩
end Covering   end   section   open Set   namespace Covering
variable {D : Type} [Monoid D]
def principal (x : D) : Set D := {y | ∃ a b, a*x*b = y}
def chains (I : Set D) : Set (Set (Set D)) :=
  {c | c ⊆ principal '' I ∧ IsChain (· ⊆ ·) c}
variable [Finite D]
theorem longest_exists (I : Set D) :
    ∃ c ∈ chains I, ∀ t ∈ chains I, t.ncard ≤ c.ncard := by
  obtain ⟨c,hc,hm⟩ := Set.Finite.exists_maximalFor Set.ncard (chains I) (toFinite _)
    ⟨∅,empty_subset _,by simp [IsChain]⟩
  exact ⟨c,hc,fun t ht => le_of_not_gt fun k => k.not_ge (hm ht k.le)⟩
noncomputable def heightJ (I : Set D) := (longest_exists I).choose.ncard
end Covering   end   section   namespace Covering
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
end Plus   end Covering   end   section   open Set   namespace Covering   namespace Free
variable {A : Type}
structure Observer (A : Type) (n : ℕ) where
  read : List A → Fin n
  times : Fin n → Fin n → Fin n
  app : ∀ u v, read (u++v) = times (read u) (read v)
instance [Finite A] (n : ℕ) : Finite (Observer A n) := by
  apply Finite.of_injective (fun o : Observer A n => (o.times,o.read [],fun a => o.read [a]))
  rintro ⟨f,t,h⟩ ⟨g,u,k⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,h0,h1⟩ := e
  have eq : f=g := by
    funext w
    induction w with
    | nil => exact h0
    | cons a w ih =>
      rw [show a::w=[a]++w from rfl,h,k,ih,congrFun h1 a]
  subst g
  rfl
def short : List A → Option (Option A)
  | [] => some none
  | [a] => some (some a)
  | _::_::_ => none
theorem short_congr {i j u v : List A} (e : short i=short j) (f : short u=short v) :
    short (i++u) = short (j++v) := by
  have aux (x : List A) : x=[] ∨ (∃ a, x=[a]) ∨ ∃ a b l, x=a::b::l := by
    rcases x with _|⟨a,_|⟨b,l⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_,rfl⟩)
    exact Or.inr (Or.inr ⟨_,_,_,rfl⟩)
  rcases aux i with rfl|⟨a,rfl⟩|⟨a,b,l,rfl⟩ <;>
    rcases aux j with rfl|⟨c,rfl⟩|⟨c,d,k,rfl⟩ <;> simp [short] at e ⊢
  · exact f
  subst c
  rcases aux u with rfl|⟨p,rfl⟩|⟨p,q,r,rfl⟩ <;>
    rcases aux v with rfl|⟨s,rfl⟩|⟨s,t,w,rfl⟩ <;> simp [short] at f ⊢
def Code (A : Type) : ℕ → Type :=
  Nat.rec.{2} (Option (Option A)) fun n prev =>
    (Observer A (n+1) → Fin (n+1)) × prev × Set (prev × prev)
theorem Code_zero (A : Type) : Code A 0 = Option (Option A) := rfl
theorem Code_succ (A : Type) (n : ℕ) :
    Code A (n+1) = ((Observer A (n+1) → Fin (n+1)) × Code A n × Set (Code A n × Code A n)) := rfl
def observe : (n : ℕ) → List A → Code A n
  | 0, w => short w
  | n+1, w => (fun o => o.read w,observe n w,
      {p | ∃ i j, i++j=w ∧ observe n i=p.1 ∧ observe n j=p.2})
instance [Finite A] (n : ℕ) : Finite (Code A n) := by
  induction n with
  | zero => rw [Code_zero]; infer_instance
  | succ n ih => rw [Code_succ]; infer_instance
theorem obs_next {n : ℕ} {u v : List A} :
    observe (n+1) u = observe (n+1) v ↔
    (fun o : Observer A (n+1) => o.read u) = (fun o => o.read v) ∧
    observe n u=observe n v ∧
    {p : Code A n × Code A n | ∃ i j, i++j=u ∧ observe n i=p.1 ∧ observe n j=p.2} =
    {p : Code A n × Code A n | ∃ i j, i++j=v ∧ observe n i=p.1 ∧ observe n j=p.2} := by
  change ((_,_,_) : (Observer A (n+1) → Fin (n+1)) × Code A n × Set (Code A n × Code A n)) =
    (_,_,_) ↔ _
  refine Iff.trans Prod.ext_iff (and_congr_right fun _ => Prod.ext_iff)
theorem forget {n k : ℕ} {u v : List A} (le : n ≤ k) (e : observe k u=observe k v) :
    observe n u=observe n v := by
  induction le with
  | refl => exact e
  | step _ ih => exact ih (obs_next.mp e).2.1
theorem cut {n : ℕ} {u v w : List A} (e : observe (n+1) (u++v) = observe (n+1) w) :
    ∃ a b, a++b=w ∧ observe n a=observe n u ∧ observe n b=observe n v :=
  (Set.ext_iff.mp (obs_next.mp e).2.2 (observe n u, observe n v)).mp ⟨u, v, rfl, rfl, rfl⟩
theorem congr_cut {n : ℕ}
    (mul : ∀ {a b c d : List A}, observe n a=observe n b → observe n c=observe n d →
      observe n (a++c)=observe n (b++d))
    {x y z t : List A} (e : observe (n+1) x=observe (n+1) y)
    (f : observe (n+1) z=observe (n+1) t)
    {i j} (eq : i++j=x++z) :
    ∃ a b, a++b=y++t ∧ observe n a=observe n i ∧ observe n b=observe n j := by
  rcases List.append_eq_append_iff.mp eq with ⟨l,rfl,rfl⟩|⟨l,rfl,rfl⟩
  · obtain ⟨a,b,rfl,ha,hb⟩ := cut e
    exact ⟨a,b++t,(List.append_assoc _ _ _).symm,ha,mul hb (forget (Nat.le_succ _) f.symm)⟩
  obtain ⟨a,b,rfl,ha,hb⟩ := cut f
  exact ⟨y++a,b,List.append_assoc _ _ _,mul (forget (Nat.le_succ _) e.symm) ha,hb⟩
theorem app_congr {n : ℕ} {x y z t : List A} (e : observe n x=observe n y)
    (f : observe n z=observe n t) : observe n (x++z)=observe n (y++t) :=
  Nat.rec
    (motive := fun m => ∀ {x y z t : List A},
      observe m x = observe m y → observe m z = observe m t →
      observe m (x ++ z) = observe m (y ++ t))
    (fun {_ _ _ _} e f => short_congr e f)
    (fun _ ih {x y z t} e f =>
      let eq := obs_next.mp e
      let fq := obs_next.mp f
      obs_next.mpr
        (And.intro
          (funext fun o =>
            Eq.trans (o.app x z)
              (Eq.trans
                (Eq.trans
                  (congrArg (fun a => o.times a (o.read z)) (congrFun eq.1 o))
                  (congrArg (fun b => o.times (o.read y) b) (congrFun fq.1 o)))
                (o.app y t).symm))
          (And.intro (ih eq.2.1 fq.2.1)
            (Set.ext fun _ =>
              Iff.intro
                (fun hp => Exists.elim hp fun _ hi => Exists.elim hi fun _ hj =>
                  Exists.elim (congr_cut ih e f hj.1) fun a ha => Exists.elim ha fun b hb =>
                    Exists.intro a (Exists.intro b
                      (And.intro hb.1 (And.intro (hb.2.1.trans hj.2.1) (hb.2.2.trans hj.2.2)))))
                (fun hp => Exists.elim hp fun _ hi => Exists.elim hi fun _ hj =>
                  Exists.elim (congr_cut ih e.symm f.symm hj.1) fun a ha => Exists.elim ha fun b hb =>
                    Exists.intro a (Exists.intro b
                      (And.intro hb.1 (And.intro (hb.2.1.trans hj.2.1) (hb.2.2.trans hj.2.2)))))))))
    n e f
theorem isolates (u : List A) : ∃ n, ∀ v, observe n u=observe n v → v=u := by
  induction u with
  | nil =>
    refine ⟨0,?_⟩
    intro v e
    change short []=short v at e
    rcases v with _|⟨a,_|⟨b,l⟩⟩ <;> simp [short] at e ⊢
  | cons a u ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    intro v h
    rw [show a::u=[a]++u from rfl] at h
    obtain ⟨i,j,rfl,hi,hj⟩ := cut h
    have he := forget (Nat.zero_le n) hi
    rw [hn j hj.symm]
    change short i=short [a] at he
    rcases i with _|⟨b,_|⟨c,l⟩⟩ <;> simp [short] at he ⊢
    exact he
end Free   end Covering   end   section   open Set Topology Filter   namespace Covering   namespace Free
variable {A : Type}
def indist (A : Type) (n : ℕ) : Setoid (List A) := Setoid.ker (observe n)
def Factor (A : Type) (n : ℕ) := Quotient (indist A n)
def proj (n : ℕ) (w : List A) : Factor A n := Quotient.mk _ w
theorem proj_iff (n : ℕ) {w v : List A} : proj n w=proj n v ↔ observe n w=observe n v :=
  Quotient.eq
theorem onto {n} (x : Factor A n) : ∃ w, proj n w=x := Quotient.exists_rep x
instance [Finite A] (n : ℕ) : Finite (Factor A n) := by
  let f : Factor A n → Code A n := Quotient.lift (observe n) (fun _ _ h => h)
  apply Finite.of_injective f
  intro x y
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  exact (proj_iff n).mpr
def times {n} (x y : Factor A n) : Factor A n :=
  Quotient.lift₂ (s₁ := indist A n) (s₂ := indist A n) (fun u v => proj n (u++v)) (fun _ _ _ _ h k =>
    (proj_iff _).mpr (app_congr h k)) x y
instance (n : ℕ) : Monoid (Factor A n) where
  one := proj n []
  mul := times
  mul_assoc x y z := by
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    obtain ⟨w,rfl⟩ := onto z
    exact congrArg (proj _) (List.append_assoc u v w)
  mul_one x := by
    obtain ⟨u,rfl⟩ := onto x
    exact congrArg (proj _) (List.append_nil u)
  one_mul x := by
    obtain ⟨u,rfl⟩ := onto x
    rfl
instance (n : ℕ) : TopologicalSpace (Factor A n) := ⊥
instance (n : ℕ) : DiscreteTopology (Factor A n) := ⟨rfl⟩
instance (n : ℕ) : ContinuousMul (Factor A n) := ⟨continuous_of_discreteTopology⟩
def diagonal (A : Type) : Submonoid ((n : ℕ) → Factor A n) where
  carrier := range (fun w n => proj n w)
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x++y,rfl⟩
abbrev Word (A : Type) := ↥(diagonal A).topologicalClosure
instance [Finite A] : CompactSpace (Word A) :=
  isCompact_iff_compactSpace.mp (diagonal A).isClosed_topologicalClosure.isCompact
def word (w : List A) : Word A :=
  ⟨fun n => proj n w,(diagonal A).le_topologicalClosure (show _ ∈ diagonal A from ⟨w,rfl⟩)⟩
theorem dense : DenseRange (word (A := A)) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ (show x.val ∈ closure ((diagonal A) : Set _) from x.property)
  rintro _ ⟨w,rfl⟩
  exact ⟨word w,⟨w,rfl⟩,rfl⟩
def coord (n : ℕ) (x : Word A) := x.val n
theorem cont (n : ℕ) : Continuous (coord (A := A) n) :=
  (continuous_apply n).comp continuous_subtype_val
theorem cylinder (n : ℕ) (x : Word A) : IsClopen {y | coord n x=coord n y} :=
  (isClopen_discrete {z | coord n x=z}).preimage (cont n)
theorem approx (x : Word A) (n : ℕ) : ∃ w, coord n x=proj n w :=
  dense.exists_mem_open (cylinder n x).isOpen ⟨x,rfl⟩
theorem isolated (u : List A) : IsOpen {word u} := by
  obtain ⟨n,hn⟩ := isolates u
  have eq : {word u} = {y | coord n (word u)=coord n y} := by
    ext x
    constructor
    · rintro rfl
      rfl
    intro e
    by_contra h
    have ho := (cylinder n (word u)).isOpen.inter (isClosed_singleton (x := word u)).isOpen_compl
    obtain ⟨v,hv,ne⟩ := dense.exists_mem_open ho ⟨x,e,h⟩
    exact ne (congrArg word (hn v ((proj_iff n).mp hv)))
  rw [eq]
  exact (cylinder n (word u)).isOpen
end Free   end Covering   end   section   open Set Topology Filter   namespace Covering   namespace Free
variable {A : Type} [Finite A]
instance : FirstCountableTopology (Word A) := by
  have h : Topology.IsInducing (fun x : Word A => x.val) := ⟨rfl⟩
  exact h.firstCountableTopology
end Free   end Covering   end   section   open Set   namespace Covering   namespace Free
variable {A : Type} [Finite A]
abbrev Lang (A : Type) := Set (Word A)
def mark (U : Lang A) (a : A) (V : Lang A) : Lang A :=
  {w | ∃ x ∈ U, ∃ y ∈ V, x*word [a]*y=w}
omit [Finite A] in
theorem mark_assoc (U V T : Lang A) (a b : A) :
    mark (mark U a V) b T = mark U a (mark V b T) := by
  ext w
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,z,hz,rfl⟩
    exact ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,by simp only [mul_assoc]⟩
  rintro ⟨x,hx,_,⟨y,hy,z,hz,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,y,hy,rfl⟩,z,hz,by simp only [mul_assoc]⟩
inductive Monomial (B : Tests (Word A)) : Lang A → Prop
  | gap {U} : U ∈ B.sets → Monomial B U
  | step {U V} (a : A) : U ∈ B.sets → Monomial B V → Monomial B (mark U a V)
namespace Monomial
variable {B : Tests (Word A)} {U V : Lang A}
omit [Finite A] in
theorem join (hu : Monomial B U) (a : A) (hv : Monomial B V) : Monomial B (mark U a V) := by
  induction hu with
  | gap h => exact .step a h hv
  | step b h _ ih =>
    rw [mark_assoc]
    exact .step b h ih
end Monomial   end Free   end Covering   end   section   open Set   namespace Covering   namespace Free
variable {A : Type}
def pol (B : Tests (Word A)) : Tests (Word A) where
  sets := {U | IsClopen U ∧ ∀ x ∈ U, ∃ V, Monomial B V ∧ x ∈ V ∧ V ⊆ U}
  clopen _ h := h.1
def bool (B : Tests (Word A)) : Tests (Word A) where
  sets := {U | B.Boolean U}
  clopen _ h := B.bool_clopen h
end Free   end Covering   end   section   open Set   namespace Covering   namespace Free
variable {A M : Type}
theorem extend [Finite M] (ν : List A → M) (op : M → M → M)
    (app : ∀ x y, ν (x++y)=op (ν x) (ν y)) :
    ∃ μ : Word A → M, (∀ l, μ (word l) = ν l) ∧ (∀ x y, μ (x*y) = op (μ x) (μ y)) ∧
    ∀ m, IsClopen {x | μ x = m} := by
  classical
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin M
  let o : Observer A n := ⟨fun l => e (ν l), fun i j => e (op (e.symm i) (e.symm j)),
    fun u v => by simp [app]⟩
  have key {i j : List A} (h : proj n i=proj n j) : ν i=ν j := by
    have he := (proj_iff n).mp h
    cases n with
    | zero => exact Fin.elim0 (e (ν i))
    | succ n => exact e.injective (congrFun (obs_next.mp he).1 o)
  let f : Factor A n → M := Quotient.lift ν (fun i j h => key ((proj_iff n).mpr h))
  let μ (x : Word A) := f (coord n x)
  refine ⟨μ,fun _ => rfl,?_,fun m =>
    (isClopen_discrete {i | f i=m}).preimage (cont n)⟩
  intro x y
  obtain ⟨u,hu⟩ := approx x n
  obtain ⟨v,hv⟩ := approx y n
  change f (coord n x * coord n y)=op (f (coord n x)) (f (coord n y))
  rw [hu,hv]
  exact app u v
end Free   end Covering   end   section   open Set Topology Filter   namespace Covering   namespace Free
structure Input (A M : Type) [Monoid M] where
  label : List A → M
  nil : label []=1
  app : ∀ u v, label (u++v)=label u*label v
  alph : M → Set A
  correct : ∀ u, alph (label u)={a | a ∈ u}
namespace Input
variable {A M : Type} [Monoid M] [Finite M] (I : Input A M)
theorem extension :
    ∃ μ : Word A → M, (∀ l, μ (word l)=I.label l) ∧ (∀ x y, μ (x*y)=μ x*μ y) ∧
      ∀ m, IsClopen {x | μ x=m} :=
  extend I.label (· * ·) I.app
noncomputable def μ := I.extension.choose
end Input   end Free   end Covering   end   section   open Set   namespace Covering   namespace Free
variable {A : Type} [Finite A] {U V : Lang A}
def ST (A : Type) : Tests (Word A) where
  sets := {U | U=∅ ∨ U=univ}
  clopen := by
    rintro _ (rfl|rfl)
    · exact isClopen_empty
    exact isClopen_univ
end Free   end Covering   end   section   open Set   namespace Covering   namespace Free
variable {A : Type}
abbrev LanguageFamily (A : Type) := Set (Set (List A))
def marked (U : Set (List A)) (a : A) (V : Set (List A)) : Set (List A) :=
  {w | ∃ i j, w=i++a::j ∧ i ∈ U ∧ j ∈ V}
inductive Polynomial (B : LanguageFamily A) : Set (List A) → Prop where
  | empty : Polynomial B ∅
  | base {U} : U ∈ B → Polynomial B U
  | union {U V} : Polynomial B U → Polynomial B V → Polynomial B (U ∪ V)
  | mark (i : A) {U V} : Polynomial B U → Polynomial B V → Polynomial B (marked U i V)
inductive Algebra (B : LanguageFamily A) : Set (List A) → Prop where
  | top : Algebra B univ
  | base {U} : U ∈ B → Algebra B U
  | inter {U V} : Algebra B U → Algebra B V → Algebra B (U ∩ V)
  | compl {U} : Algebra B U → Algebra B Uᶜ
def BP (B : LanguageFamily A) : LanguageFamily A := {U | Algebra {V | Polynomial B V} U}
def straubing (A : Type) : ℕ → LanguageFamily A :=
  Nat.rec {U | U=∅ ∨ U=univ} fun _ prev => BP prev
def dotDepth (A : Type) : ℕ → LanguageFamily A :=
  Nat.rec {U | U=∅ ∨ U={[]} ∨ U={[]}ᶜ ∨ U=univ} fun _ prev => BP prev
variable [Finite A]
def coversWords {J : Type} (B : LanguageFamily A) (K : Set (List A)) (L : J → Set (List A)) :=
  ∃ F : Finset (Set (List A)), (∀ U ∈ F, U ∈ B ∧ ∃ j, Disjoint U (L j)) ∧
    K ⊆ ⋃ U ∈ F, U
end Free   end Covering   end   section   open Set   namespace Covering   namespace Free
structure Machine (A : Type) where
  Q : Type
  [states : Fintype Q]
  [eqState : DecidableEq Q]
  start : Q
  step : Q → A → Q
  final : Q → Bool
attribute [instance] Machine.states Machine.eqState
namespace Machine
variable {A : Type} (D E : Machine A)
def dfa : DFA A D.Q := ⟨D.step,D.start,{q | D.final q=true}⟩
def run (w : List A) := w.foldl D.step D.start
def lang := {w | D.final (D.run w) = true}
theorem accepts (w : List A) : w ∈ D.lang ↔ w ∈ D.dfa.accepts := Iff.rfl
def constant (b : Bool) : Machine A where
  Q := Unit
  start := ()
  step _ _ := ()
  final _ := b
def neg : Machine A := {D with final := fun q => !(D.final q)}
def pair (op : Bool → Bool → Bool) : Machine A where
  Q := D.Q × E.Q
  start := (D.start,E.start)
  step p a := (D.step p.1 a,E.step p.2 a)
  final p := op (D.final p.1) (E.final p.2)
def join := D.pair E (· || ·)
def meet := D.pair E (· && ·)
variable [DecidableEq A]
def bridge (i : A) : Machine A where
  Q := D.Q × Finset E.Q
  start := (D.start,∅)
  step p a := (D.step p.1 a, (p.2.image fun q => E.step q a) ∪
    (if a=i ∧ D.final p.1=true then {E.start} else ∅))
  final p := decide (∃ q ∈ p.2, E.final q=true)
end Machine   end Free   end Covering   end   section   open Set   namespace Covering   namespace Free   namespace Machine
variable {A : Type}
abbrev Stream (A : Type) := ℕ → List (Machine A)
def layer (s : Stream A) (b : Bool) (op : List (Machine A) → List (Machine A)) : Stream A :=
  Nat.rec [constant b] fun n prev => prev ++ (s n ++ op prev)
def boolOps (l : List (Machine A)) :=
  l.map neg ++ l.flatMap fun D => l.map D.meet
variable [DecidableEq A] (letters : List A)
def polOps (l : List (Machine A)) :=
  l.flatMap fun D => l.flatMap fun E => D.join E :: letters.map (D.bridge E)
end Machine   end Free   end Covering   end   section   open Set   namespace Covering   namespace Free   namespace Machine
variable {A : Type} [Fintype A] (D E : Machine A)
def reach : ℕ → Finset D.Q :=
  Nat.rec {D.start} fun _ prev =>
    prev ∪ Finset.univ.filter fun q => ∃ p ∈ prev, ∃ i, D.step p i=q
def misses := decide (∀ q ∈ D.reach (Fintype.card D.Q), D.final q ≠ true)
def separate := (D.meet E).misses
def included := D.separate E.neg
def sum : List (Machine A) → Machine A
  | [] => constant false
  | D::l => D.join (sum l)
end Machine   end Free   end Covering   end   section   open Set   namespace Covering   namespace Free   namespace Machine
variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] (E : J → Machine A)
def safe (F : Machine A) := decide (∃ j, F.separate (E j)=true)
end Machine   end Free   end Covering   end   section   open Set   namespace Covering   namespace Free
variable {A B Q : Type}
abbrev Short (A : Type) (n : ℕ) := {w : List A // w.length ≤ n}
instance [Finite A] (n : ℕ) : Finite (Short A n) :=
  ((finite_lists _ (finite_univ (α := A)) n).subset (t := {w : List A | w.length ≤ n})
    (fun _ h => ⟨h,fun i _ => mem_univ i⟩)).to_subtype
end Free   end Covering   end   section   open Set   namespace Covering   namespace Free   namespace Input
variable {A M : Type} [Monoid M] [Fintype M] [DecidableEq M] [Fintype A] (I : Input A M)
abbrev Piece := {m : M // m ∈ range I.label}
abbrev Guard := {m : M // m ∈ range I.label ∧ m*m=m ∧ m≠1}
def unitPiece : I.Piece := ⟨1,[],I.nil⟩
end Input   end Free   end Covering   end   section   open Set   namespace Covering   namespace Free   namespace Input
variable {A M : Type} [Monoid M] [Fintype M] (I : Input A M)
abbrev State := Short A (Fintype.card M) × Option I.Guard × I.Piece
def start : I.State := (⟨[],Nat.zero_le _⟩,none,I.unitPiece)
end Input   end Free   end Covering   end   section   open Set Filter   namespace Covering   namespace Free
variable {A G P : Type}
def emptyWord (A : Type) : Machine A where
  Q := Bool
  start := true
  step _ _ := false
  final b := b
end Free   end Covering   end   section   open Set   namespace Covering   namespace Free
inductive Basis where
  | st
  | dd
variable {A J : Type}
def hierarchy (b : Basis) (A : Type) : ℕ → LanguageFamily A :=
  match b with
  | .st => straubing A
  | .dd => dotDepth A
namespace Machine
def baseList : Basis → List (Machine A)
  | .st => [constant false,constant true]
  | .dd => [constant false,emptyWord A,(emptyWord A).neg,constant true]
variable [DecidableEq A] (b : Basis) (letters : List A)
def enumerate : ℕ → Stream A :=
  Nat.rec (fun _ => baseList b) fun _ prev =>
    layer (layer prev false (polOps letters)) true boolOps
variable [Fintype A] [Fintype J] (k : ℕ) (D : Machine A) (E : J → Machine A)
def trial (n : ℕ) := D.included (sum ((enumerate b letters k n).filter (safe E)))
theorem uniform_search (all : ∀ a, a ∈ letters) :
    (∃ n, trial b letters k D E n=true) ↔
    coversWords (hierarchy b A k) D.lang (fun j => (E j).lang) := by sorry
omit [DecidableEq A] in
def baseDecision := D.included (sum ((baseList b).filter (safe E)))
omit [DecidableEq A] in
theorem zero_correct :
    baseDecision b D E=true ↔ coversWords (hierarchy b A 0) D.lang (fun j => (E j).lang) := by sorry
end Machine   end Free   end Covering   end   section   open Set Filter Topology   namespace Covering   namespace Free
variable {A : Type} [Finite A]
def DD (A : Type) [Finite A] : Tests (Word A) where
  sets := {U | U=∅ ∨ U={1} ∨ U={1}ᶜ ∨ U=univ}
  clopen := by
    have unit : IsClopen ({1} : Lang A) := ⟨isClosed_singleton,isolated []⟩
    rintro _ (rfl|rfl|rfl|rfl)
    · exact isClopen_empty
    · exact unit
    · exact unit.compl
    exact isClopen_univ
def booleanLevel (b : Basis) (A : Type) [Finite A] : ℕ → Tests (Word A) :=
  Nat.rec (Basis.casesOn b (ST A) (DD A)) fun _ prev => bool (pol prev)
def positive (b : Basis) (A : Type) [Finite A] (n : ℕ) := pol (booleanLevel b A n)
end Free   end Covering   end   section   open Set Filter Topology   namespace Covering   namespace Free
variable {A : Type} [Finite A]
def prior (b : Basis) (A : Type) [Finite A] (n : ℕ) : Comparison (Word A) :=
  Nat.casesOn n (booleanLevel b A 0).compare fun n => (positive b A n).compare
theorem all_powers (b : Basis) (n : ℕ) {e w v : Word A}
    (lim : Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e)) (idem : e*e=e)
    (le : (prior b A n).rel v w) : (positive b A n).compare.rel (e*w) (e*v*e) := by sorry
theorem insertion_law (b : Basis) (n : ℕ) (w : Word A) :
    ∃ e, e*e=e ∧ Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e) ∧
      ∀ v, (prior b A n).rel v w → (positive b A n).compare.rel (e*w) (e*v*e) := by sorry
namespace Input
variable {M : Type} [Monoid M] (I : Input A M) (b : Basis) (n : ℕ)
theorem all_cover [Finite M] {J : Type} (acc : Option J → Set M) :
    coversWords (hierarchy b A (n+1)) (I.label ⁻¹' acc none) (fun j => I.label ⁻¹' acc (some j)) ↔
    ¬∃ f : Option J → M, (∀ i, f i ∈ acc i) ∧ Pointlike (positive b A n).compare I.μ (range f) := by sorry
theorem all_chains [Finite M] (U : Set M) :
    Pointlike (positive b A n).compare I.μ U ↔
      ∀ l : List M, (∀ i ∈ l, i ∈ U) → ∃ x, (positive b A n).compare.spells I.μ x l := by sorry
end Input   end Free   end Covering   end   section   open Set   namespace Covering
variable {C A B X : Type}
inductive Weak (r : A → B → Prop) : Tree A → Tree B → Prop
  | hit {a b l k} (root : r a b) (kids : ∀ t ∈ l, Weak r t (.node b k)) : Weak r (.node a l) (.node b k)
  | skip {b k t u} (mem : u ∈ k) (below : Weak r t u) : Weak r t (.node b k)
namespace Weak
theorem refl {r : A → A → Prop} (h : ∀ a, r a a) (t : Tree A) : Weak r t t := by
  apply Tree.pieces_induction (P := fun u => Weak r u u) t
  intro a l _ ih
  exact .hit (h a) fun u hu => .skip hu (ih u hu)
theorem compose {r : A → B → Prop} {s : B → C → Prop} {p : A → C → Prop}
    (tr : ∀ {a b c}, r a b → s b c → p a c)
    {u : Tree A} {v : Tree B} {w : Tree C} (h : Weak r u v) (g : Weak s v w) :
    Weak p u w := by
  induction g generalizing u with
  | skip m _ ih => exact .skip m (ih h)
  | @hit b c k l e kids ih =>
    revert h
    apply Tree.pieces_induction (P := fun t => Weak r t (.node b k) → Weak p t (.node c l)) u
    intro a f _ it ht
    cases ht with
    | hit d hk => exact .hit (tr d e) fun t m => it t m (hk t m)
    | skip m sub => exact ih _ m sub
end Weak   end Covering   end   section   open Set   namespace Covering   namespace Weak
variable {C : Type} {r : C → C → Prop} [IsPreorder C r]
instance : IsPreorder (Tree C) (Weak r) where
  refl t := Weak.refl (fun _ => refl_of r _) t
  trans _ _ _ := compose (r := r) (s := r) (p := r) (fun h k => trans_of r h k)
end Weak   end Covering   end   section   open Set   namespace Covering   namespace Presentation
variable {A B : Type}
def language (r : A → B → Prop) (P : Finset (Tree B)) :=
  {t | ∃ u ∈ P, Weak r t u}
def mapsTo (s : B → B → Prop) (P Q : Finset (Tree B)) :=
  ∀ t ∈ P, ∃ u ∈ Q, Weak s t u
end Presentation   end Covering   end   section   open Set   namespace Covering   namespace Presentation
abbrev Bag (A : Type) := {s : Finset A // s.Nonempty}
abbrev Raw (M X : Type) := M × Finset X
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
theorem inclusion (P Q : Forest M X r) :
    language permits P ⊆ language permits Q ↔ mapsTo (lift (lift below)) P Q := by sorry
end Presentation   end Covering   end   section   open Set   namespace Covering   namespace Presentation
variable {M X : Type} {r : X → X → Prop}
variable [IsPreorder X r]
instance : IsPreorder (Finset X) (dominates r) where
  refl _ x hx := ⟨x,hx,refl_of r _⟩
  trans _ _ _ h k x hx := by
    obtain ⟨y,hy,d⟩ := h x hx
    obtain ⟨z,hz,e⟩ := k y hy
    exact ⟨z,hz,trans_of r d e⟩
instance : IsPreorder (Bag X) (lift r) where
  refl _ := refl_of (dominates r) _
  trans _ _ _ := trans_of (dominates r)
end Presentation   end Covering   end   section   open Set   namespace Covering
variable {C X : Type}
def piecesOf (B : Set (Tree C)) := ⋃ t ∈ B, t.pieces
def forbiddenBasis (r : C → C → Prop) (S B : Set (Tree C)) :=
  B.Finite ∧ B ⊆ Sᶜ ∧ ∀ t ∈ Sᶜ, ∃ u ∈ B, Weak r u t
end Covering   end   section   open Set   namespace Covering   namespace Presentation
variable {X Y M : Type} {r : X → X → Prop}
instance : IsPreorder (Full M X r) below where
  refl _ := ⟨rfl,Subset.rfl⟩
  trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩
end Presentation   end Covering   end   section   open Set Filter Topology Sum   namespace Covering   namespace Free   namespace Alt
variable {A Q R : Type} [Finite A] [Finite Q] [Finite R]
omit [Finite A] in
theorem extend_run (D : DFA A Q) :
    ∃ f : Word A → Q → Q, (∀ l, f (word l) = fun q => D.evalFrom q l) ∧
      (∀ x y, f (x*y) = (f y) ∘ (f x)) ∧ ∀ g, IsClopen {x | f x=g} :=
  extend (fun l q => D.evalFrom q l) (fun x y => y ∘ x)
    (fun x y => funext fun q => D.evalFrom_of_append q x y)
noncomputable def run (D : DFA A Q) := (extend_run D).choose
end Alt   end Free   end Covering   end   section   open Set   namespace Covering   namespace Free
variable {A B D : Type} [Finite A] [Monoid B] [Monoid D] [Finite B] [Finite D] [PartialOrder D] (F : Word A → B → Prop) (P : Word A → D) (hc : ∀ b, IsClosed {w | F w b}) (cl : ∀ e, IsClosed {w | e ≤ P w}) (hm : ∀ x y, P (x*y)=P x*P y) (mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
include hc cl hm mono in
theorem finite_enlargement :
    heightJ (univ : Set D) ≤ Nat.card D ∧
    ∀ (u : Word A) (b : B), u ∈ closure {w | Plus (fun p : Word A × B => F p.1 p.2) (w,b)} →
      stages (fullAlgebra D) F P (heightJ (univ : Set D)) u b (P u) := by sorry
variable [PartialOrder B]
def bothHull (G : Word A → B → D → Prop) (w : Word A) (b : B) (e : D) :=
  ∀ T : Word A → B → D → Prop, Saturated (fullAlgebra D) T →
    (∀ x a c d, T x a d → c ≤ a → T x c d) → (∀ x a d, G x a d → T x a d) → T w b e
def bothStages : ℕ → Word A → B → D → Prop :=
  Nat.rec (bothHull (fun w b d => F w b ∧ d ≤ P w)) fun _ prev =>
    bothHull (fun w b d => prev w b d ∨
      (w*w=w ∧ b*b=b ∧ ∃ e, prev w b e ∧ e*e=e ∧ d=e*P w*e))
include hc cl hm mono in
theorem ordered_enlargement (u : Word A) (b : B)
    (h : ∃ c, b ≤ c ∧ u ∈ closure {w | Plus (fun p : Word A × B => F p.1 p.2) (w,c)}) :
    bothStages F P (heightJ (univ : Set D)) u b (P u) := by sorry
end Free   end Covering   end   section   open Set   namespace Covering   namespace Rooted
variable {X C Y : Type}
abbrev Mark (C : Type) := {m : Set C // m.Nonempty}
def dom [Preorder C] (a b : Mark C) := ∀ i ∈ a.val, ∃ j ∈ b.val, i ≤ j
instance [Preorder C] : IsPreorder (Mark C) dom where
  refl _ i m := ⟨i,m,le_rfl⟩
  trans _ _ _ h k i hi := by
    obtain ⟨j,hj,le⟩ := h i hi
    obtain ⟨l,hl,le'⟩ := k j hj
    exact ⟨l,hl,le.trans le'⟩
variable [PartialOrder X] (A : X → Mark C)
def model : Frame X (Mark C) :=
  preorderFrame X (Mark C) fun x m => m.val ⊆ (A x).val
def theta (c : X) := {t | (model A).above c t}
def atClass (c : X) : Tree (Mark C) → Prop
  | .node m l => m = A c ∧ ∀ t ∈ l, (model A).above c t
variable [Preorder C] (down : ∀ x a b, a ∈ (A x).val → b ≤ a → b ∈ (A x).val)
theorem finite_basis [Finite C] (c : X) : ∃ B, forbiddenBasis dom (theta A c) B := by sorry
variable [TopologicalSpace X] [T2Space X] [CompactSpace X] (cl : IsClosed {p : X × X | p.1 ≤ p.2}) (ha : ∀ a, IsClosed {x | a ∈ (A x).val})
include down cl ha in
theorem specified_root (c : X) {B} (basis : forbiddenBasis dom (theta A c) B) :
    ∃ T, atClass A c T ∧ T.root = A c ∧ theta A c = {u | Weak dom u T} ∧
      vertices T ≤ 2 ^ 2 ^ (piecesOf B).ncard := by sorry
end Rooted   end Covering   end   section   open Set   namespace Covering   namespace Grid   open Free Presentation
def Req (M : Type) : ℕ → Type :=
  Nat.rec.{2} M fun _ prev => ℕ × Tree prev
end Grid   end Covering   end   section   open Set Topology   namespace Covering   namespace Representatives
variable {X : Type} [PartialOrder X]
def original (X : Type) [PartialOrder X] : Frame X X :=
  preorderFrame X X Eq
def replacement (O : X → Set X) (F : Set X) : Frame X X :=
  preorderFrame X X fun y x => y ∈ F ∧ x ∈ O y
variable [TopologicalSpace X] (O : X → Set X)
def works (p : X) (F V : Set X) :=
  F.Finite ∧ F ⊆ Ici p ∧ IsOpen V ∧ p ∈ V ∧
  ∀ x ∈ V, ∀ t, (original X).above x t → (replacement O F).above p t
variable [CompactSpace X] (cl : IsClosed {z : X × X | z.1 ≤ z.2})
include cl
variable [T2Space X]
theorem compact_representatives (hn : ∀ x, O x ∈ 𝓝 x) (p : X) :
    ∃ F V, works O p F V := by sorry
end Representatives   end Covering   end   section   open Set   namespace Covering   namespace Grid
variable {X Y M : Type}
inductive Sync (p : X → X → Prop) : Tree X → Tree X → Prop
  | node {a b} (m : p a b) (l : List (Tree X × Tree X))
      (kids : ∀ i ∈ l, Sync p i.1 i.2) :
      Sync p (.node a (l.map Prod.fst)) (.node b (l.map Prod.snd))
def keep (t : ℕ) : (n : ℕ) → Req M n → Req M n → Prop
  | 0, a, b => a=b
  | n+1, a, b => (n < t → a.1=b.1) ∧ Sync (keep t n) a.2 b.2
def atMost (i B : ℕ) : (n : ℕ) → Req M n → Prop
  | 0, _ => True
  | n+1, a => (i=n → a.1 ≤ B) ∧ everywhere (atMost i B n) a.2
def safe : (n : ℕ) → Req M n → Req M n → Prop
  | 0, a, b => a=b
  | n+1, a, b => Sync (safe n) a.2 b.2 ∧
      ((a.2=b.2 ∧ a.1 ≤ b.1) ∨
        ∃ i < n, ∃ B, Sync (keep i n) a.2 b.2 ∧ everywhere (atMost i B n) a.2 ∧
          ¬ everywhere (atMost i B n) b.2)
end Grid   end Covering   end   section   open Set   namespace Covering   namespace Cyclic   open Grid Free   noncomputable section
variable {M X Y : Type}
def peak [LinearOrder Y] [OrderBot Y] (f : X → Y) (l : List X) : Y := by
  classical
  exact l.toFinset.sup f
def largest (f : X → ℕ) (t : Tree X) : ℕ :=
  match (), (), (), (), t with
  | (), (), (), (), .node a l => max (f a) (peak id (l.map (largest f)))
def high (i : ℕ) : (n : ℕ) → Req M n → ℕ :=
  Nat.rec (fun _ => 0) fun n rec r => if i=n then r.1 else largest rec r.2
def change : (n : ℕ) → Req M n → Req M n → Prop :=
  Nat.rec (fun a b => a=b) fun n rec a b => Sync rec a.2 b.2 ∧
    ((a.2=b.2 ∧ a.1 ≤ b.1) ∨
      toLex (fun i : Fin n => largest (high i.val n) a.2) <
      toLex (fun i : Fin n => largest (high i.val n) b.2))
end   end Cyclic   end Covering   end   section   open Set Filter Topology   namespace Covering   namespace Cyclic   open Grid Free   noncomputable section
variable {M : Type} {n k : ℕ}
variable [Monoid M] [Finite M]
omit [Monoid M] [Finite M] in
theorem safe_change (n) (a b : Req M n) (h : safe n a b) : change n a b := by sorry
end   end Cyclic   end Covering   end   section   open Set Sum   namespace Covering   namespace Free   namespace Alt
variable {A Q : Type} [Finite A] [Fintype Q]
def bit (k : ℕ) := decide (k%2=1)
def Chain (D : DFA A Q) (n m : ℕ) (f : ℕ → Word A) :=
  (∀ b k, k < m → (positive b A n).compare.rel (f k) (f (k+1))) ∧
  ∀ k, k ≤ m → (run D (f k) D.start ∈ D.accept ↔ bit k=true)
abbrev Letters (n : ℕ) := Bool ⊕ Fin n ⊕ Bool ⊕ Unit
end Alt   end Free   end Covering   end   section   open Set Sum   namespace Covering   namespace Free   namespace Alt
variable {A Q : Type} [Finite A] [Fintype Q] [DecidableEq A]
def accepts (D : DFA A Q) : Lang A := {x | run D x D.start ∈ D.accept}
end Alt   end Free   end Covering   end   section   open Set Sum   namespace Covering   namespace Free   namespace Alt
variable {A Q : Type} [Finite A] [Fintype Q] [DecidableEq A]
variable (D : DFA A Q) (a : Basis) (n : ℕ)
def rigid (x : Word A) := ∀ y z, (positive a A n).compare.rel x y →
  (positive a A n).compare.Same y z → run D y D.start=run D z D.start
end Alt   end Free   end Covering   end   section   open Set Sum   namespace Covering   namespace Free   namespace Alt
variable {A Q : Type} [Finite A] [Fintype Q]
theorem sharp_language (n : ℕ) (large : 0 < n) :
    Nat.card (Letters n)=n+1+4 ∧
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA (Letters n) Q), Nat.card Q=2*(n+1)+2 ∧
      (∀ m, ∃ f, Chain D n m f ∧ f 0*f 0=f 0 ∧ ∀ a, rigid D a n (f 0)) ∧
      (∀ a, accepts D ∈ (positive a (Letters n) (n+1)).sets) ∧
      ∀ b, {w | w ∈ D.accepts} ∉ hierarchy b (Letters n) (n+1) := by sorry
end Alt   end Free   end Covering   end
