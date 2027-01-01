module

public import Covering.Table

@[expose] public section
open Set
namespace Covering

variable {W B D : Type} [TopologicalSpace W] [Monoid W] [Monoid B]

structure Semiclosed (T : W → B → Prop) : Prop where
  closed : ∀ b, IsClosed {w | T w b}
  mul : ∀ {u v b c}, T u b → T v c → T (u*v) (b*c)

def semihull (F : W → B → Prop) (x : W) (b : B) :=
  ∀ T : W → B → Prop, Semiclosed T → (∀ u c, F u c → T u c) → T x b

theorem semihull_closed (F : W → B → Prop) : Semiclosed (semihull F) where
  closed b := closed_all fun _ => closed_all fun h => closed_all fun _ => h.closed b
  mul h k := fun T ht hb => ht.mul (h T ht hb) (k T ht hb)

/-- An explicit carrier allows pointwise operations on families of templates. -/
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

def FullAt (J : Algebra D) (F : W → B → Prop) (P : W → D) (n : ℕ) :=
  ∀ w b, semihull F w b → stages J F P n w b (P w)

theorem stages_elim {J : Algebra D} {F : W → B → Prop} {P : W → D}
    {T : W → B → D → Prop} (ht : Saturated J T)
    (base : ∀ w b d, F w b → d ∈ J.carrier → d ≤ P w → T w b d)
    (enlarge : ∀ w b e, T w b e → w*w=w → b*b=b → J.mul e e=e → T w b (J.mul (J.mul e (P w)) e))
    (n : ℕ) {w : W} {b : B} {d : D} (h : stages J F P n w b d) : T w b d := by
  induction n generalizing w b d with
  | zero =>
    rw [stages] at h
    exact h T ht fun x c e hx => base x c e hx.1 hx.2.1 hx.2.2
  | succ n ih =>
    rw [stages] at h
    apply h T ht
    rintro x c d (hx|⟨hw,hb,e,he,hi,rfl⟩)
    · exact ih hx
    exact enlarge x c e (ih he) hw hb hi

section
variable [Monoid D]

def fullAlgebra (D : Type) [Monoid D] : Algebra D := ⟨univ,(· * ·)⟩

theorem stages_bound (F : W → B → Prop) (P : W → D)
    (mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (hm : ∀ x y, P (x*y)=P x*P y) (hc : ∀ d, IsClosed {w | d ≤ P w})
    (n : ℕ) {w : W} {b : B} {d : D} (h : stages (fullAlgebra D) F P n w b d) : d ≤ P w := by
  have ht : Saturated (fullAlgebra D) (fun x (_ : B) e => e ≤ P x) := by
    refine ⟨fun _ => hc,?_,fun hi _ hj => hj.trans hi⟩
    intro x y _ _ i j hi hj
    rw [hm]
    exact mono hi hj
  refine stages_elim ht (fun _ _ _ _ _ => id) ?_ n h
  intro x _ e he hx _ _
  have hid : P x*P x=P x := by rw [← hm,hx]
  exact (mono (mono he (le_refl (P x))) he).trans (by rw [hid,hid])

omit [Monoid W] in
theorem finite_closed_exists {I : Type} [Finite I] {P : W → I → Prop}
    (h : ∀ i, IsClosed {w | P w i}) : IsClosed {w | ∃ i, P w i} := by
  rw [show {w | ∃ i, P w i} = ⋃ i,{w | P w i} by ext; simp]
  exact isClosed_iUnion_of_finite h

theorem hull_lower [Finite B] [Finite D] (mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (μ : W → B) (hm : ∀ x y, μ (x*y)=μ x*μ y)
    (hf : ∀ b, IsClosed {x | μ x=b}) {F : W → D → Prop}
    {w : W} {d : D} (h : generated F w d) :
    ∃ e, d ≤ e ∧ semihull (fun x (b : B × D) => μ x=b.1 ∧ F x b.2) w (μ w,e) := by
  let Z : W → B × D → Prop := fun x b => μ x=b.1 ∧ F x b.2
  let T (x : W) (a : D) := ∃ e, a ≤ e ∧ semihull Z x (μ x,e)
  have ht : ClosedTable T := by
    constructor
    · intro a
      apply finite_closed_exists
      intro e
      by_cases le : a ≤ e
      · have eq : {x | a ≤ e ∧ semihull Z x (μ x,e)} =
            ⋃ b : B, {x | μ x=b} ∩ {x | semihull Z x (b,e)} := by
          ext x
          constructor
          · exact fun k => mem_iUnion.mpr ⟨μ x,rfl,k.2⟩
          intro hx
          obtain ⟨b,he,hz⟩ := mem_iUnion.mp hx
          exact ⟨le,(show μ x=b from he).symm ▸ hz⟩
        rw [eq]
        exact isClosed_iUnion_of_finite fun b => (hf b).inter ((semihull_closed Z).closed (b,e))
      simp [le]
    · rintro x y a b ⟨i,hi,hs⟩ ⟨j,hj,ht⟩
      refine ⟨i*j,mono hi hj,?_⟩
      rw [hm]
      exact (semihull_closed Z).mul hs ht
    rintro x a b ⟨e,he,h⟩ hb
    exact ⟨e,hb.trans he,h⟩
  exact h T ht (fun _ i hi => ⟨i,le_rfl,fun _ _ hz => hz _ _ ⟨rfl,hi⟩⟩)

end
end Covering
