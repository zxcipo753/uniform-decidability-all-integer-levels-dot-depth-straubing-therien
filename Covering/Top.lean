module

public import Covering.Enlarge

@[expose] public section
open Set

namespace Covering

variable {A W M : Type} [Monoid W] [TopologicalSpace W] [Monoid M]

def atomGraph (D : Words A W) (μ : W → M) (x : W) (m : M) := atom D x ∧ μ x=m

def upperFull (D : Words A W) (R : Comparison W) (μ : W → M) :=
  FullAt (fullAlgebra (Families M)) (atomGraph D μ) (upper R μ) (H M)

variable (D : Words A W) (R : Comparison W) (μ : W → M)

theorem graph_hull [Finite M] (hm : ∀ x y, μ (x*y)=μ x*μ y)
    (hf : ∀ m, IsClosed {w | μ w=m}) (w : W) : semihull (atomGraph D μ) w (μ w) := by
  intro T ht hb
  have c : IsClosed {w | T w (μ w)} := by
    have eq : {w | T w (μ w)} = ⋃ m, {w | μ w=m} ∩ {w | T w m} := by
      ext x
      constructor
      · exact fun h => mem_iUnion.mpr ⟨μ x,rfl,h⟩
      intro h
      obtain ⟨i,hi,ht'⟩ := mem_iUnion.mp h
      change T x (μ x)
      exact (show μ x=i from hi).symm ▸ ht'
    rw [eq]
    exact isClosed_iUnion_of_finite fun m => (hf m).inter (ht.closed m)
  apply D.dense.induction_on (p := fun x => T x (μ x)) w c
  intro l
  induction l with
  | nil => exact hb _ _ ⟨⟨[],rfl,by simp⟩,rfl⟩
  | cons a l ih =>
    rw [show a::l=[a]++l from rfl,D.append,hm]
    exact ht.mul (hb _ _ ⟨⟨[a],rfl,le_rfl⟩,rfl⟩) ih

theorem project_stage (n : ℕ) {w : W} {m : M} {E : Families M}
    (h : stages (fullAlgebra (Families M)) (atomGraph D μ) (upper R μ) n w m E) :
    grade (initial D R μ) (upper R μ) n w E := by
  let F := initial D R μ
  let Q := upper R μ
  have sat (k) : Saturated (fullAlgebra (Families M)) (fun x (_ : M) d => grade F Q k x d) :=
    ⟨fun _ => (grade_table F Q k).closed,(grade_table F Q k).mul,
      fun h _ => (grade_table F Q k).down h⟩
  induction n generalizing w m E with
  | zero =>
    rw [stages] at h
    exact h _ (sat 0) fun _ _ _ hx =>
      gen_base (F := F) ⟨hx.1.1,hx.2.2⟩
  | succ n ih =>
    rw [stages] at h
    apply h _ (sat (n+1))
    rintro p b d (hp|⟨e,_,i,hi,k,rfl⟩)
    · exact promote F Q n (ih hp)
    exact gen_base (F := enrich Q (grade F Q n)) (Or.inr ⟨e,i,ih hi,k,rfl⟩)

theorem top_truth [Finite M] (hm : ∀ x y, μ (x*y)=μ x*μ y)
    (hf : ∀ m, IsClosed {w | μ w=m}) (full : upperFull D R μ) (w : W)
    {E : Families M} (he : E ≤ upper R μ w) :
    truth D R μ w ⟨μ w,E,⟨H M,Nat.lt_succ_self _⟩⟩ :=
  ⟨rfl,(grade_table _ _ _).down
    (project_stage D R μ (H M) (full w (μ w) (graph_hull D μ hm hf w))) he⟩

theorem true_frame [Finite M] (R₁ : Comparison W) (hm : ∀ x y, μ (x*y)=μ x*μ y)
    (hf : ∀ m, IsClosed {w | μ w=m}) (full : upperFull D R μ) :
    ∃ (X : Type) (_ : Finite X) (G : Frame X (Color M)) (σ : W → X),
      (R₁.frame (truth D R μ)).Exact G ∧ (∀ x, ∃ a, G.allows x a) ∧ G.Weakening Color.below ∧
      (∀ x y, R₁.rel x y → G.rel (σ x) (σ y)) ∧
      (∀ x y, R₁.rel x y → R₁.rel y x → σ x = σ y) ∧
      (∀ x a, truth D R μ x a → G.allows (σ x) a) ∧
      (∀ x y, G.rel x y → G.rel y x → x = y) := by
  apply Frame.exact_frame (R₁.frame (truth D R μ))
  · intro w
    exact ⟨_,top_truth D R μ hm hf full w le_rfl⟩
  intro x a b h k
  exact truth_down D R μ (x := x) (a := a) (b := b) h k

end Covering
