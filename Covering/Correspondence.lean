module

public import Covering.Automata
public import Covering.Bound

@[expose] public section
open Set
namespace Covering
variable {A W M B : Type} [TopologicalSpace W] [Monoid W] [Monoid M] [Monoid B]

/-- Fiberwise closure with the finite label coordinate kept fixed. -/
theorem hull_products [ContinuousMul W] (F : W → B → Prop) (x : W) (b : B) :
    semihull F x b ↔ x ∈ closure {u | Plus (fun p : W × B => F p.1 p.2) (u,b)} := by
  let S (b : B) := {u | Plus (fun p : W × B => F p.1 p.2) (u,b)}
  constructor
  · intro h
    apply h (fun u m => u ∈ closure (S m)) ⟨fun _ => isClosed_closure,?_⟩
      (fun _ _ k => subset_closure (Plus.one k))
    intro u v i j hu hv
    have c : IsClosed {p : W × W | p.1*p.2 ∈ closure (S (i*j))} :=
      isClosed_closure.preimage (continuous_fst.mul continuous_snd)
    have sub : S i ×ˢ S j ⊆ {p : W × W | p.1*p.2 ∈ closure (S (i*j))} := by
      rintro ⟨l,r⟩ ⟨hl,hr⟩
      exact subset_closure (Plus.append hl hr)
    exact closure_minimal sub c (show (u,v) ∈ closure (S i ×ˢ S j) by
      rw [closure_prod_eq]; exact ⟨hu,hv⟩)
  intro h
  refine closure_minimal ?_ ((semihull_closed F).closed b) h
  have aux (p : W × B) (hp : Plus (fun p : W × B => F p.1 p.2) p) :
      semihull F p.1 p.2 := by
    induction hp with
    | one k => exact fun _ _ m => m _ _ k
    | cons k _ ih => exact (semihull_closed F).mul (fun _ _ m => m _ _ k) ih
  exact fun u k => aux (u,b) k

theorem true_stage [Finite M] (D : Words A W) (R : Comparison W) (μ : W → M)
    (hm : ∀ x y, μ (x*y)=μ x*μ y) (hf : ∀ m, IsClosed {w | μ w=m})
    (w : W) (a : Color M) :
    truth D R μ w a ↔
    stages (fullAlgebra (Families M)) (atomGraph D μ) (upper R μ) a.level.val w a.label a.upper := by
  let T := stages (fullAlgebra (Families M)) (atomGraph D μ) (upper R μ)
  have lift (n : ℕ) (w E) (h : grade (initial D R μ) (upper R μ) n w E) :
      T n w (μ w) E := by
    have ct {U : W → M → Families M → Prop} (sat : Saturated (fullAlgebra (Families M)) U) :
        ClosedTable (fun x e => U x (μ x) e) := by
      refine ⟨?_,?_,fun h l => sat.down h (mem_univ _) l⟩
      · intro d
        have eq : {x | U x (μ x) d} = ⋃ m, {x | μ x=m} ∩ {x | U x m d} := by
          ext x
          constructor
          · exact fun k => mem_iUnion.mpr ⟨_,rfl,k⟩
          intro k
          obtain ⟨i,hi,hx⟩ := mem_iUnion.mp k
          change U x (μ x) d
          rw [show μ x=i from hi]
          exact hx
        rw [eq]
        exact isClosed_iUnion_of_finite fun m => (hf m).inter (sat.closed m d)
      intro x y i j hi hj
      rw [hm]
      exact sat.mul hi hj
    unfold T
    induction n generalizing w E with
    | zero =>
      rw [grade] at h
      rw [stages]
      intro U sat base
      exact h _ (ct sat) fun _ _ k => base _ _ _ ⟨⟨k.1,rfl⟩,mem_univ _,k.2⟩
    | succ n ih =>
      rw [grade] at h
      rw [stages]
      intro U sat base
      apply h _ (ct sat)
      rintro x d (k|⟨he,i,hi,hid,rfl⟩)
      · exact base _ _ _ (Or.inl (ih _ _ k))
      exact base _ _ _ (Or.inr ⟨he,by rw [← hm,he],i,ih _ _ hi,hid,rfl⟩)
  constructor
  · intro h
    rw [← h.1]
    exact lift _ _ _ h.2
  intro h
  refine ⟨?_,project_stage D R μ _ h⟩
  have sat : Saturated (fullAlgebra (Families M)) (fun x m _ => μ x=m) :=
    ⟨fun m _ => hf m,fun {x y _ _ _ _} u v => (hm x y).trans (congrArg₂ (· * ·) u v),
      fun k _ _ => k⟩
  exact stages_elim sat (fun _ _ _ h _ _ => h.2) (fun _ _ _ k _ _ _ => k) _ h

namespace Free
namespace Input
variable [Finite A] [Finite M] (I : Input A M)

theorem Q_mul (x y : Word A) : I.model.Qval (x*y)=I.model.Qval x*I.model.Qval y :=
  upper_mul I.model.law₂ I.μ I.mul x y

theorem grade_iff (w : Word A) (a : Color M) :
    I.model.colors w a ↔ stages (fullAlgebra (Families M)) (atomGraph (words A) I.μ)
      I.model.Qval a.level.val w a.label a.upper :=
  true_stage _ _ _ I.mul I.model.fibers _ _

theorem split (x y : Word A) (a : Color M) (h : I.model.colors (x*y) a) :
    ∃ b c, I.model.colors x b ∧ I.model.colors y c ∧ Color.product a b c :=
  splitting I.model.D I.model.hi I.μ I.model.unit I.mul h

theorem P_mul (K : ℕ) (x y : Word A) :
    I.model.Pval K (x*y)=timesLower (I.model.Pval K x) (I.model.Pval K y) :=
  I.model.P_mul K x y

theorem unfolding {X : Type} [Fintype X] (G : Frame X (Color M))
    (ex : (I.model.lo.frame I.model.colors).Exact G) (inh : ∀ p, ∃ b, G.allows p b)
    (s : X) (a : Color M) (h : G.allows s a) :
    ∃ u, I.model.colors u a ∧ satisfies I.model.lo I.model.colors u
      (decorated G (unroll G (Fintype.card X) s)) :=
  unfold_state _ _ _ (truth_closed _ _ _ I.model.fibers) inh ex h

end Input
end Free
end Covering
