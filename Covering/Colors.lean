module

public import Covering.Grades
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section
open Set
namespace Covering

noncomputable def H (M : Type) := Nat.card (M × Families M)

structure Color (M : Type) where
  label : M
  upper : Families M
  level : Fin (H M + 1)

variable {A W M X : Type} [Monoid W] [TopologicalSpace W] [Monoid M]

namespace Color

instance [Finite M] : Finite (Color M) :=
  Finite.of_injective (fun a => (a.label,a.upper,a.level)) (by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    simp_all)

def below (a b : Color M) := a.label=b.label ∧ a.level=b.level ∧ a.upper ≤ b.upper

def product (a b c : Color M) :=
  a.label=b.label*c.label ∧ a.level=b.level ∧ a.level=c.level ∧ a.upper ≤ b.upper*c.upper

noncomputable def top (s : M) (S : Set M) : Color M := ⟨s,Families.down S,⟨H M,Nat.lt_succ_self _⟩⟩

end Color

def atom (D : Words A W) (w : W) := ∃ l, D.word l=w ∧ l.length ≤ 1

def initial (D : Words A W) (R : Comparison W) (μ : W → M) (w : W) (E : Families M) :=
  atom D w ∧ E ≤ upper R μ w

def truth (D : Words A W) (R : Comparison W) (μ : W → M) (w : W) (a : Color M) :=
  μ w = a.label ∧ grade (initial D R μ) (upper R μ) a.level.val w a.upper

variable (D : Words A W) (R : Comparison W) (μ : W → M)

theorem truth_down : (R.frame (truth D R μ)).Weakening Color.below := by
  intro w a b h hw
  change truth D R μ w a at h
  change truth D R μ w b
  refine ⟨h.1.trans hw.1.symm,?_⟩
  rw [hw.2.1]
  exact (grade_table _ _ _).down h.2 hw.2.2

theorem truth_closed (hf : ∀ s, IsClosed {w | μ w=s}) (a : Color M) :
    IsClosed {w | truth D R μ w a} :=
  (hf a.label).inter ((grade_table _ _ _).closed _)

theorem initial_one (h1 : μ 1=1) : generated (initial D R μ) 1 1 := by
  apply gen_base
  refine ⟨⟨[],D.nil,by simp⟩,?_⟩
  intro S hS
  exact ⟨hS.1,1,R.refl _,fun s hs => ⟨1,h1.trans (show s = (1 : M) from hS.2 hs).symm,R.same_refl _⟩⟩

variable [FirstCountableTopology W] [ContinuousMul W] [T2Space W]

theorem initial_split (h1 : μ 1=1) (w : W) (E : Families M) (h : initial D R μ w E) :
    splits (generated (initial D R μ)) w E := by
  intro x y e
  obtain ⟨l,hl,hlen⟩ := h.1
  obtain ⟨i,j,hij,hi,hj⟩ := D.finite_cut (e.symm.trans hl.symm)
  have g := gen_base h
  have g1 := initial_one D R μ h1
  rw [← hij,List.length_append] at hlen
  have hnil : i.length=0 ∨ j.length=0 := by omega
  rcases hnil with hnil|hnil
  · rw [List.length_eq_zero_iff.mp hnil,D.nil] at hi
    rw [← hi,one_mul] at e
    exact ⟨1,E,hi ▸ g1,e ▸ g,by rw [one_mul]⟩
  rw [List.length_eq_zero_iff.mp hnil,D.nil] at hj
  rw [← hj,mul_one] at e
  exact ⟨E,1,e ▸ g,hj ▸ g1,by rw [mul_one]⟩

variable [CompactSpace W] [Finite M]

omit [FirstCountableTopology W] [Finite M] in
theorem truth_bound (law : ProductLaws R) (hm : ∀ x y, μ (x*y)=μ x*μ y)
    (hf : ∀ s, IsClosed {w | μ w=s}) {w : W} {a : Color M} (h : truth D R μ w a) :
    a.upper ≤ upper R μ w :=
  grade_bound Families.mul_mono _ _ (upper_mul law μ hm) (upper_closed R μ hf)
    (fun _ _ hk => hk.2) _ h.2

theorem splitting (h1 : μ 1=1) (hm : ∀ x y, μ (x*y)=μ x*μ y)
    {x y : W} {a : Color M} (h : truth D R μ (x*y) a) :
    ∃ b c, truth D R μ x b ∧ truth D R μ y c ∧ Color.product a b c := by
  obtain ⟨U,V,hu,hv,hl⟩ := grade_split Families.mul_mono _ _ D.equidivisible D.openMul
    (initial_split D R μ h1) _ h.2 x y rfl
  exact ⟨⟨μ x,U,a.level⟩,⟨μ y,V,a.level⟩,⟨rfl,hu⟩,⟨rfl,hv⟩,
    h.1.symm.trans (hm x y),rfl,rfl,hl⟩

theorem color_laws (h1 : μ 1=1) (hm : ∀ x y, μ (x*y)=μ x*μ y) :
    ColorLaws (truth D R μ) Color.product := by
  refine ⟨?_,splitting D R μ h1 hm⟩
  rintro x y a b c ⟨he,hl,hr,h⟩ ⟨hx,hb⟩ ⟨hy,hc⟩
  refine ⟨by rw [hm,hx,hy,he],?_⟩
  rw [← hl] at hb
  rw [← hr] at hc
  have g := grade_table (initial D R μ) (upper R μ) a.level.val
  exact g.down (g.mul hb hc) h

theorem lower_product (R₁ : Comparison W) (law : ProductLaws R₁)
    (h1 : μ 1=1) (hm : ∀ x y, μ (x*y)=μ x*μ y) (x y : W) :
    P R₁ (truth D R μ) (x*y) =
    templateProduct Color.product (P R₁ (truth D R μ) x) (P R₁ (truth D R μ) y) :=
  P_product law (color_laws D R μ h1 hm) _ _

end Covering
