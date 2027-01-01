module

public import Covering.Coherence

@[expose] public section
open Set
namespace Covering
namespace Free

variable {A B M D : Type} [Monoid B] [PartialOrder B] [Finite B] [Monoid D] [PartialOrder D]
    [Finite D] [Finite A]

omit [Finite A] in
theorem larger_color (F : Word A → B → Prop)
    (mb : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d)
    {u b} (h : generated F u b) : ∃ c, b ≤ c ∧ semihull F u c := by
  let T (w : Word A) (a : B) := ∃ c, a ≤ c ∧ semihull F w c
  have closed : ClosedTable T := by
    constructor
    · intro a
      apply finite_closed_exists
      intro c
      by_cases e : a ≤ c
      · simpa only [e,true_and] using (semihull_closed F).closed c
      simp [e]
    · rintro x y i j ⟨b,hb,hx⟩ ⟨c,hc,hy⟩
      exact ⟨_,mb hb hc,(semihull_closed F).mul hx hy⟩
    rintro x i j ⟨a,e,k⟩ l
    exact ⟨a,l.trans e,k⟩
  exact h T closed fun _ _ e => ⟨_,le_rfl,fun _ _ base => base _ _ e⟩

theorem full_profile (P : Word A → D) (F : Word A → B → Prop)
    (mb : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (md : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (hc : ∀ b, IsClosed {w | F w b}) (cl : ∀ d, IsClosed {w | d ≤ P w})
    (hm : ∀ x y, P (x*y)=P x*P y)
    {u b} (h : generated F u b) (n : ℕ) (le : heightJ (univ : Set D) ≤ n) :
    bothStages F P n u b (P u) := by
  obtain ⟨c,k,t⟩ := larger_color F mb h
  have m := (finite_enlargement F P hc cl hm md).2 _ _ ((hull_products _ _ _).mp t)
  exact both_includes F P _ (stages_raise m le) k

variable [Monoid M] [PartialOrder M]

theorem capped_grade (P : Word A → M) (u : Word A)
    (hm : ∀ x y, P (x*y)=P x*P y)
    (cl : ∀ m, IsClosed {x | m ≤ P x})
    (mul : ∀ {a b c d : M}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (wqo : WellQuasiOrdered ((· ≤ ·) : M → M → Prop)) :
    ∃ H : ℕ, ∀ (B D : Type) [Monoid B] [PartialOrder B] [Finite B]
      [Monoid D] [PartialOrder D] [Finite D]
      (_ : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d)
      (_ : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
      (F : Word A → B → Prop) (_ : ∀ b, IsClosed {w | F w b}) (π : M →* D)
      (_ : Monotone π) (b : B), generated F u b →
      ∀ G ≥ Nat.card D, ∀ n ≥ min G H, n ≤ G →
        bothStages F (π ∘ P) n u b (π (P u)) := by
  obtain ⟨H,k⟩ := width_independent P u hm cl mul wqo
  refine ⟨H,?_⟩
  intro B D _ _ _ _ _ _ mb md F hc π mp b h G le n hn _
  rcases le_total G H with g|g
  · rw [min_eq_left g] at hn
    have closed (d : D) : IsClosed {x | d ≤ (π ∘ P) x} := by
      obtain ⟨T,fin,sub,gen⟩ := finite_obstructions wqo {a | d ≤ π a}
      have e : {x | d ≤ (π ∘ P) x} = ⋃ i ∈ T, {x | i ≤ P x} := by
        ext x
        constructor
        · intro m
          obtain ⟨i,hi,k⟩ := gen (P x) m
          exact mem_iUnion₂.mpr ⟨i,hi,k⟩
        intro m
        obtain ⟨i,hi,k⟩ := mem_iUnion₂.mp m
        exact le_trans (sub hi) (mp k)
      rw [e]
      exact fin.isClosed_biUnion fun i _ => cl i
    exact full_profile (π ∘ P) F mb md hc closed
      (fun x y => by simp only [Function.comp_apply,hm,map_mul]) h n
      ((heightJ_card _).trans (le.trans hn))
  rw [min_eq_right g] at hn
  obtain ⟨c,hc',m⟩ := larger_color F mb h
  exact both_includes F _ n (k B D F hc π mp c m n hn) hc'

end Free

variable {W C : Type} [TopologicalSpace W]

def profileAt (R : Comparison W) (ok : W → C → Prop) (K : ℕ) (x : W) :=
  {t : Template C | vertices t ≤ K ∧ satisfies R ok x t}

theorem profile_product [Mul W] [ContinuousMul W] [CompactSpace W]
    {R : Comparison W} {ok : W → C → Prop} {prod : C → C → C → Prop}
    (law : ProductLaws R) (color : ColorLaws ok prod) (K : ℕ) (x y : W) :
    profileAt R ok K (x*y) = templateProduct prod (profileAt R ok K x) (profileAt R ok K y) := by
  ext t
  constructor
  · rintro ⟨sz,h⟩
    obtain ⟨u,v,m,hu,hv⟩ := template_split law color _ h
    exact ⟨u,⟨(joined_size m).1 ▸ sz,hu⟩,v,⟨(joined_size m).2 ▸ sz,hv⟩,m⟩
  rintro ⟨u,⟨sz,hu⟩,v,⟨_,hv⟩,m⟩
  exact ⟨(joined_size m).1.trans_le sz,template_mul law color m hu hv⟩

theorem persistent {r : C → C → Prop} (wqo : WellQuasiOrdered r)
    (ok : W → C → Prop) (closed : ∀ i, IsClosed {x | ok x i})
    (down : ∀ x a b, r a b → ok x b → ok x a) (p : W) :
    ∃ U : Set W, IsOpen U ∧ p ∈ U ∧ ∀ x ∈ U, ∀ i, ok x i → ok p i := by
  obtain ⟨B,fin,sub,gen⟩ := finite_obstructions wqo {a | ¬ok p a}
  refine ⟨_,(fin.isClosed_biUnion fun b _ => closed b).isOpen_compl,?_,?_⟩
  · intro h
    obtain ⟨i,hi,k⟩ := mem_iUnion₂.mp h
    exact sub hi k
  intro x hx i k
  by_contra no
  obtain ⟨a,ha,e⟩ := gen i no
  exact hx (mem_iUnion₂.mpr ⟨a,ha,down x _ _ e k⟩)

end Covering
