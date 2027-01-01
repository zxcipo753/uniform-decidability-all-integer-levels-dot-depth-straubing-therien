module

public import Covering.Top

@[expose] public section
open Set

namespace Covering
variable {A W M X : Type} [Monoid W] [TopologicalSpace W] [Monoid M]

structure Setting (A W M : Type) [Monoid W] [TopologicalSpace W] [Monoid M] where
  D : Words A W
  lo : Comparison W
  hi : Comparison W
  μ : W → M
  alph : M → Set A
  unit : μ 1=1
  mul : ∀ x y, μ (x*y)=μ x*μ y
  fibers : ∀ m, IsClosed {w | μ w=m}
  law₁ : ProductLaws lo
  law₂ : ProductLaws hi
  refine : ∀ x y, hi.rel x y → lo.Same x y
  alphabet : ∀ x y, lo.rel x y → alph (μ x)=alph (μ y)
  simple : ∀ x, atom D x → ∀ y, lo.rel x y → y=x

def lowerAlg (M : Type) [Monoid M] (K : ℕ) : Algebra (Lower M) := ⟨valid K,timesLower⟩

namespace Setting

variable (S : Setting A W M)
def colors := truth S.D S.hi S.μ
def Qval := upper S.hi S.μ
def atoms := S.μ '' {x | atom S.D x}
def Pval := restrictedP S.lo S.colors
def base := initial S.D S.hi S.μ
def atLevel := grade S.base S.Qval

def sources : ℕ → W → Families M → Prop
  | 0 => S.base
  | n+1 => fun w e => S.atLevel n w e ∨
      (w*w=w ∧ ∃ i, S.atLevel n w i ∧ i*i=i ∧ e ≤ i*S.Qval w*i)

def graph (k : ℕ) (w : W) (b : M × Families M) := S.μ w=b.1 ∧ S.sources k w b.2

def lowerFull (K : ℕ) := ∀ k, k ≤ H M →
  FullAt (lowerAlg M K) (S.graph k) (S.Pval K)
    (Nat.card ((M × Families M) × {L : Lower M // valid K L}))

structure Projection (G : Frame X (Color M)) (σ : W → X) : Prop where
  mono : ∀ x y, S.lo.rel x y → G.rel (σ x) (σ y)
  same : ∀ x y, S.lo.rel x y → S.lo.rel y x → σ x=σ y
  push : ∀ x a, S.colors x a → G.allows (σ x) a

theorem valid_P (K : ℕ) (x : W) : valid K (S.Pval K x) := by
  apply restricted_valid
  intro w a b h k
  exact truth_down S.D S.hi S.μ (x := w) (a := a) (b := b) h k

theorem P_maps {G : Frame X (Color M)} {σ : W → X} (proj : S.Projection G σ)
    {K : ℕ} {x : W} {t : Template (Color M)} (h : t ∈ S.Pval K x) : maps G (σ x) t :=
  satisfied_maps G σ proj.mono proj.same proj.push h.2

theorem P_alph (K : ℕ) (x : W) :
    allColors (S.Pval K x) (fun b => S.alph b.label=S.alph (S.μ x)) := by
  intro t ht
  apply satisfied_nodes ht.2
  intro y a hy ha
  rw [← ha.1]
  exact (S.alphabet x y hy).symm

theorem from_sources (k : ℕ) {w : W} {d : Families M} (h : S.atLevel k w d) :
    generated (S.sources k) w d := by
  cases k with
  | zero => exact h
  | succ k =>
    unfold atLevel at h
    rw [grade] at h
    apply h _ (generated_table _)
    rintro x e (hx|⟨he,i,hi,hid,rfl⟩)
    · exact gen_base (Or.inl hx)
    exact gen_base (Or.inr ⟨he,i,hi,hid,le_rfl⟩)

variable [Finite M]

theorem joint_P {G : Frame X (Color M)} {σ : W → X} (proj : S.Projection G σ)
    (full : upperFull S.D S.hi S.μ) {x : W} {a : Color M} (h : S.colors x a) (K : ℕ) :
    joint G a (S.Pval K x) (S.Qval x) := by
  rintro U ⟨hn,u,hu,hr⟩ s hs
  obtain ⟨y,hy,he⟩ := hr s hs
  have low := S.refine x y (S.hi.trans hu he.1)
  have hu' : U ∈ (S.Qval y).val := ⟨hn,u,he.2,hr⟩
  have ht := top_truth S.D S.hi S.μ S.mul S.fibers full y (Families.down_le hu')
  rw [hy] at ht
  exact ⟨σ y,σ x,proj.mono _ _ low.2,proj.push _ _ ht,proj.push _ _ h,
    fun _ ht' => S.P_maps proj ht'⟩

variable [CompactSpace W] [T2Space W] [ContinuousMul W]

omit [Finite M] in
theorem P_atom (K : ℕ) {x : W} (h : atom S.D x) :
    allColors (S.Pval K x) (atomColor (S.μ x)) := by
  intro t ht
  apply satisfied_nodes ht.2
  intro y a hy ha
  have ey := S.simple x h y hy
  subst y
  have hb := truth_bound S.D S.hi S.μ S.law₂ S.mul S.fibers ha
  rw [upper_atom S.hi S.μ (fun y e => S.simple x h y (S.refine _ _ e).1)] at hb
  exact ⟨ha.1.symm,hb⟩

omit [Finite M] [ContinuousMul W] in
theorem P_closed (K : ℕ) (L : Lower M) : IsClosed {x | L ⊆ S.Pval K x} := by
  change IsClosed {x | ∀ ⦃t⦄, t ∈ L → vertices t ≤ K ∧ satisfies S.lo S.colors x t}
  apply closed_all
  intro t
  apply closed_all
  intro _
  by_cases h : vertices t ≤ K
  · simp only [h,true_and]
    exact satisfied_closed (truth_closed S.D S.hi S.μ S.fibers) t
  simp [h]

variable [FirstCountableTopology W]

theorem P_mul (K : ℕ) (x y : W) :
    S.Pval K (x*y) = timesLower (S.Pval K x) (S.Pval K y) :=
  restricted_product S.law₁ (color_laws S.D S.hi S.μ S.unit S.mul) K x y

end Setting
end Covering
