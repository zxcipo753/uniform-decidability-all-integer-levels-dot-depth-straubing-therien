module

public import Covering.Compact
public import Mathlib.Data.Fintype.Sets

@[expose] public section
open Set
namespace Covering

variable {W M : Type} [TopologicalSpace W]

def Pointlike (R : Comparison W) (μ : W → M) (S : Set M) : Prop :=
  ∃ u : W, ∀ s ∈ S, ∃ v, μ v = s ∧ R.Same u v

def Q (R : Comparison W) (μ : W → M) (x : W) : Set (Set M) :=
  {S | S.Nonempty ∧ ∃ u, R.rel x u ∧ ∀ s ∈ S, ∃ v, μ v = s ∧ R.Same u v}

def setMul [Mul M] (U V : Set M) : Set M := {m | ∃ i ∈ U, ∃ j ∈ V, i*j = m}

def familyMul [Mul M] (E F : Set (Set M)) : Set (Set M) :=
  {S | S.Nonempty ∧ ∃ U ∈ E, ∃ V ∈ F, S ⊆ setMul U V}

theorem point_Q {R : Comparison W} {μ : W → M} {S : Set M} (hn : S.Nonempty) :
    Pointlike R μ S ↔ ∃ x, S ∈ Q R μ x := by
  constructor
  · rintro ⟨u,h⟩
    exact ⟨u,hn,u,R.refl u,h⟩
  · rintro ⟨_,_,u,_,h⟩
    exact ⟨u,h⟩

theorem Q_product [Mul W] [ContinuousMul W] [CompactSpace W] [Mul M] {R : Comparison W}
    (law : ProductLaws R) (μ : W → M) (hm : ∀ a b, μ (a*b) = μ a * μ b) (x y : W) :
    Q R μ (x*y) = familyMul (Q R μ x) (Q R μ y) := by
  ext S
  constructor
  · rintro ⟨hn,u,h,hrep⟩
    obtain ⟨a,b,ha,hb,_,hc⟩ := law.common_cut h
    refine ⟨hn,μ '' {i | R.Same a i},⟨⟨μ a,a,R.same_refl a,rfl⟩,a,ha,?_⟩,
      μ '' {j | R.Same b j},⟨⟨μ b,b,R.same_refl b,rfl⟩,b,hb,?_⟩,?_⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact ⟨i,rfl,hi⟩
    · rintro _ ⟨i,hi,rfl⟩
      exact ⟨i,rfl,hi⟩
    intro s hs
    obtain ⟨v,rfl,hv⟩ := hrep s hs
    obtain ⟨i,j,rfl,hi,hj⟩ := hc v ⟨hv.2,hv.1⟩
    exact ⟨μ i,⟨i,hi,rfl⟩,μ j,⟨j,hj,rfl⟩,(hm i j).symm⟩
  · rintro ⟨hn,U,⟨_,a,ha,hU⟩,V,⟨_,b,hb,hV⟩,hs⟩
    refine ⟨hn,a*b,law.mul ha hb,?_⟩
    intro s h
    obtain ⟨i,hi,j,hj,rfl⟩ := hs h
    obtain ⟨l,rfl,hl⟩ := hU i hi
    obtain ⟨r,rfl,hr⟩ := hV j hj
    exact ⟨l*r,hm l r,law.mul_same hl hr⟩

theorem Q_closed [CompactSpace W] [T2Space W] (R : Comparison W)
    (μ : W → M) (hf : ∀ s, IsClosed {x | μ x = s}) (S : Set M) :
    IsClosed {x | S ∈ Q R μ x} := by
  by_cases hn : S.Nonempty
  · simp only [Q,mem_ofPred_eq,hn,true_and]
    apply closed_some
    apply IsClosed.inter (R.closed_rel continuous_fst continuous_snd)
    apply closed_all
    intro s
    apply closed_all
    intro _
    apply closed_some
    exact ((hf s).preimage continuous_snd).inter
      (R.closed_same continuous_fst.snd continuous_snd)
  · simp [Q,hn]

namespace Comparison

variable (R : Comparison W) (μ : W → M)

def spells (x : W) : List M → Prop
  | [] => True
  | s :: l => ∃ y, R.rel x y ∧ μ y = s ∧ spells y l

theorem spells_mono {x y : W} (h : R.rel x y) (l : List M) :
    R.spells μ y l → R.spells μ x l := by
  cases l with
  | nil => exact id
  | cons s l =>
    rintro ⟨z,hz,he,hs⟩
    exact ⟨z,R.trans h hz,he,hs⟩

theorem spells_append (x : W) (l k : List M) (h : R.spells μ x (l++k)) :
    R.spells μ x l ∧ R.spells μ x k := by
  induction l generalizing x with
  | nil => exact ⟨trivial,h⟩
  | cons s l ih =>
    obtain ⟨y,hxy,hy,h'⟩ := h
    obtain ⟨a,b⟩ := ih y h'
    exact ⟨⟨y,hxy,hy,a⟩,R.spells_mono μ hxy k b⟩

variable [T2Space W] [CompactSpace W] (hf : ∀ s, IsClosed {x | μ x = s})
include hf

theorem spells_closed (l : List M) : IsClosed {x | R.spells μ x l} := by
  induction l with
  | nil => simp [spells]
  | cons s l ih =>
    simp only [spells]
    apply closed_some
    exact (R.closed_rel continuous_fst continuous_snd).inter
      (((hf s).inter ih).preimage continuous_snd)

theorem rich {S : Set M} {K : Set W} (hc : IsClosed K)
    (h : ∀ l : List M, (∀ i ∈ l, i ∈ S) → ∃ x ∈ K, R.spells μ x l) :
    ∃ x ∈ K, ∀ l : List M, (∀ i ∈ l, i ∈ S) → R.spells μ x l := by
  classical
  let I := {l : List M // ∀ i ∈ l, i ∈ S}
  have join (f : Finset I) : ∃ l : I, ∀ i ∈ f, ∀ x : W, R.spells μ x l.val → R.spells μ x i.val := by
    induction f using Finset.induction_on with
    | empty => exact ⟨⟨[],by simp⟩,by simp⟩
    | @insert i f _ ih =>
      obtain ⟨l,hl⟩ := ih
      refine ⟨⟨i.val ++ l.val,?_⟩,?_⟩
      · intro a ha
        exact (List.mem_append.mp ha).elim (i.property a) (l.property a)
      intro j hj x hx
      obtain ⟨a,b⟩ := R.spells_append μ x i.val l.val hx
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact a
      exact hl j hj x b
  obtain ⟨x,hx,h'⟩ := compact_choice hc (fun i : I => R.spells_closed μ hf i.val) fun f => by
    obtain ⟨l,hl⟩ := join f
    obtain ⟨y,hy,hs⟩ := h l l.property
    exact ⟨y,hy,fun i hi => hl i hi y hs⟩
  exact ⟨x,hx,fun l hl => h' ⟨l,hl⟩⟩

theorem point_chains (S : Set M) :
    Pointlike R μ S ↔ ∀ l : List M, (∀ i ∈ l, i ∈ S) → ∃ x, R.spells μ x l := by
  constructor
  · rintro ⟨u,hu⟩ l hl
    refine ⟨u,?_⟩
    suffices ∀ x, R.Same u x → R.spells μ x l from this u (R.same_refl u)
    induction l with
    | nil => exact fun _ _ => trivial
    | cons s l ih =>
      intro x hx
      obtain ⟨y,hy,hr⟩ := hu s (hl s List.mem_cons_self)
      exact ⟨y,R.trans hx.2 hr.1,hy,ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) y hr⟩
  intro h
  let K := {x | ∀ l : List M, (∀ i ∈ l, i ∈ S) → R.spells μ x l}
  have hc : IsClosed K := closed_all fun l => closed_all fun _ => R.spells_closed μ hf l
  obtain ⟨u,_,hu⟩ := R.rich μ hf (S := S) isClosed_univ fun l hl =>
    (h l hl).imp fun _ hx => ⟨mem_univ _,hx⟩
  obtain ⟨x,hx,hm⟩ := R.maximal hc ⟨u,hu⟩
  refine ⟨x,?_⟩
  intro s hs
  obtain ⟨y,⟨hxy,hy⟩,hr⟩ := R.rich μ hf (S := S)
    ((R.closed_rel (continuous_const (y := x)) continuous_id).inter (hf s)) fun l hl => by
      obtain ⟨y,hxy,hy,ht⟩ := hx (s::l) fun i hi => by
        rcases List.mem_cons.mp hi with rfl|hi
        · exact hs
        exact hl i hi
      exact ⟨y,⟨hxy,hy⟩,ht⟩
  exact ⟨y,hy,hxy,hm y hr hxy⟩

end Comparison
end Covering
