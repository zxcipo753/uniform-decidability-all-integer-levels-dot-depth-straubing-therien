module

public import Covering.Downsets

@[expose] public section
open Set
namespace Covering
namespace Observation

variable {M : Type} [Monoid M] [PartialOrder M]
    (mul : ∀ {a b c d : M}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (wqo : WellQuasiOrdered ((· ≤ ·) : M → M → Prop))

def contexts (d a : M) := {xy : M × M | d ≤ xy.1*a*xy.2}

def test (goals : Set M) (a : M) := {t : goals × M × M | t.2 ∈ contexts t.1.val a}

abbrev Carrier (goals : Set M) := ↥(range (test goals))

def observe (goals : Set M) (a : M) : Carrier goals := ⟨test goals a,a,rfl⟩

variable {goals : Set M}

theorem onto (q : Carrier goals) : ∃ x, observe goals x=q := by
  obtain ⟨x,hx⟩ := q.property
  exact ⟨x,Subtype.ext hx⟩

noncomputable def rep (q : Carrier goals) := (onto q).choose

theorem observe_rep (q : Carrier goals) : observe goals (rep q) = q := (onto q).choose_spec

theorem compatibility {a b c d : M} (h : observe goals a ≤ observe goals b)
    (k : observe goals c ≤ observe goals d) : observe goals (a*c) ≤ observe goals (b*d) := by
  change test goals (a*c) ⊆ test goals (b*d)
  change test goals a ⊆ test goals b at h
  change test goals c ⊆ test goals d at k
  rintro ⟨i,x,y⟩ m
  change i.val ≤ x*(a*c)*y at m
  change i.val ≤ x*(b*d)*y
  have n : i.val ≤ x*b*(c*y) := h (a := (i,x,c*y)) (by
    change i.val ≤ x*a*(c*y); simpa only [mul_assoc] using m)
  have u : i.val ≤ (x*b)*d*y := k (a := (i,x*b,y)) (by
    change i.val ≤ x*b*c*y; simpa only [mul_assoc] using n)
  simpa only [mul_assoc] using u

noncomputable instance (goals : Set M) : Mul (Carrier goals) :=
  ⟨fun p q => observe goals (rep p*rep q)⟩

theorem observe_mul (goals : Set M) (x y : M) :
    observe goals (x*y) = observe goals x*observe goals y := by
  change observe goals (x*y) = observe goals (rep (observe goals x)*rep (observe goals y))
  exact le_antisymm (compatibility (by rw [observe_rep]) (by rw [observe_rep]))
    (compatibility (by rw [observe_rep]) (by rw [observe_rep]))

noncomputable instance (goals : Set M) : Monoid (Carrier goals) where
  one := observe goals 1
  mul_assoc a b c := by
    obtain ⟨x,rfl⟩ := onto a
    obtain ⟨y,rfl⟩ := onto b
    obtain ⟨z,rfl⟩ := onto c
    simp only [← observe_mul,mul_assoc]
  one_mul a := by
    obtain ⟨x,rfl⟩ := onto a
    change observe goals 1*observe goals x=_
    rw [← observe_mul,one_mul]
  mul_one a := by
    obtain ⟨x,rfl⟩ := onto a
    change observe goals x*observe goals 1=_
    rw [← observe_mul,mul_one]

noncomputable def hom (goals : Set M) : M →* Carrier goals :=
  ⟨⟨observe goals,rfl⟩,observe_mul goals⟩

theorem ordered {a b c d : Carrier goals} (h : a ≤ b) (k : c ≤ d) : a*c ≤ b*d :=
  compatibility (by rw [observe_rep,observe_rep]; exact h)
    (by rw [observe_rep,observe_rep]; exact k)

include mul in
theorem monotone (goals : Set M) : Monotone (observe goals) := by
  intro a b e
  change test goals a ⊆ test goals b
  rintro ⟨i,x,y⟩ m
  exact le_trans (show i.val ≤ x*a*y from m) (mul (mul le_rfl e) le_rfl)

theorem reflects {d a : M} (m : d ∈ goals) (h : observe goals d ≤ observe goals a) :
    d ≤ a := by
  change test goals d ⊆ test goals a at h
  have k : d ≤ 1*a*1 := h (a := (⟨d,m⟩,1,1)) (show d ≤ 1*d*1 by simp)
  simpa using k

include wqo mul in
theorem finite_single (d : M) : (range (contexts d)).Finite := by
  classical
  let S := {p : M × M × M | d ≤ p.1*p.2.1*p.2.2}
  obtain ⟨B,fin,sub,gen⟩ := finite_obstructions (wqo.prod (wqo.prod wqo)) S
  let : Finite B := fin.to_subtype
  let eval (L : Set B) := {p : M × M | ∃ i ∈ L, i.val.1 ≤ p.1 ∧ i.val.2.2 ≤ p.2}
  refine (finite_range eval).subset ?_
  rintro _ ⟨a,rfl⟩
  refine ⟨{i | i.val.2.1 ≤ a},?_⟩
  ext p
  constructor
  · rintro ⟨i,m,h,k⟩
    exact le_trans (show d ≤ i.val.1*i.val.2.1*i.val.2.2 from sub i.property)
      (mul (mul h m) k)
  intro h
  obtain ⟨i,hi,e,f,g⟩ := gen (p.1,a,p.2) h
  exact ⟨⟨i,hi⟩,f,e,g⟩

include wqo mul in
theorem finite_goals (finite : goals.Finite) : Finite (Carrier goals) := by
  let : Finite goals := finite.to_subtype
  let : ∀ i : goals, Finite ↥(range (contexts i.val)) :=
    fun i => (finite_single mul wqo _).to_subtype
  let f (q : Carrier goals) := fun i : goals =>
    (⟨contexts i.val (rep q),rep q,rfl⟩ : ↥(range (contexts i.val)))
  apply Finite.of_injective f
  intro a b e
  rw [← observe_rep a,← observe_rep b]
  apply Subtype.ext
  change test goals (rep a) = test goals (rep b)
  ext t
  have k : contexts t.1.val (rep a) = contexts t.1.val (rep b) :=
    congrArg Subtype.val (congrFun e t.1)
  exact iff_of_eq (congrArg (t.2 ∈ ·) k)

include wqo mul in
theorem closed_upper {W : Type} [TopologicalSpace W] (P : W → M)
    (cl : ∀ d, IsClosed {x | d ≤ P x}) (q : Carrier goals) :
    IsClosed {x | q ≤ observe goals (P x)} := by
  obtain ⟨B,fin,sub,gen⟩ := finite_obstructions wqo {a | q ≤ observe goals a}
  have eq : {x | q ≤ observe goals (P x)} = ⋃ b ∈ B, {x | b ≤ P x} := by
    ext x
    constructor
    · intro h
      obtain ⟨b,hb,k⟩ := gen _ h
      exact mem_iUnion₂.mpr ⟨b,hb,k⟩
    intro h
    obtain ⟨b,hb,e⟩ := mem_iUnion₂.mp h
    exact le_trans (sub hb) (monotone mul goals e)
  rw [eq]
  exact fin.isClosed_biUnion fun i _ => cl i

end Observation
end Covering
