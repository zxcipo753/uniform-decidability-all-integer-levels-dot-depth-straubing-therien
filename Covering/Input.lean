module

public import Covering.Levels

@[expose] public section
open Set Topology Filter
namespace Covering
namespace Free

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
theorem on_word (l : List A) : I.μ (word l)=I.label l := I.extension.choose_spec.1 l
theorem mul (x y : Word A) : I.μ (x*y)=I.μ x*I.μ y := I.extension.choose_spec.2.1 x y
theorem fiber (m : M) : IsClopen {x | I.μ x=m} := I.extension.choose_spec.2.2 m

variable [Finite A]
noncomputable def alphabet : Alphabet A := Classical.choice alphabet_exists

theorem alph_eq (x : Word A) : I.alph (I.μ x)=(alphabet (A := A)).alph x := by
  let a := alphabet (A := A)
  obtain ⟨l,hl,he⟩ := dense.exists_mem_open
    ((I.fiber (I.μ x)).isOpen.inter (a.fiber (a.alph x)).isOpen) ⟨x,rfl,rfl⟩
  change I.μ (word l)=I.μ x at hl
  change a.alph (word l)=a.alph x at he
  rw [← hl,I.on_word,I.correct]
  exact (a.finite l).symm.trans he

noncomputable def model : Setting A (Word A) M where
  D := words A
  lo := alphabet.P₁.compare
  hi := alphabet.P₂.compare
  μ := I.μ
  alph := I.alph
  unit := (I.on_word []).trans I.nil
  mul := I.mul
  fibers m := (I.fiber m).isClosed
  law₁ := alphabet.comparison₁
  law₂ := alphabet.comparison₂
  refine _ _ h := refine_bool h
  alphabet x y h := by rw [I.alph_eq,I.alph_eq]; exact alphabet.alph_low h
  simple := alphabet.simple₁

theorem powers : ∃ ω, I.model.Powers ω := by
  choose ω hi hl using (omega_limit (A := A))
  refine ⟨ω,hl,?_,?_⟩
  · intro v w e
    apply alphabet.insertion₁ (hl w) (hi w)
    apply (alphabet.zeroth _ _).mpr
    rw [← I.alph_eq,← I.alph_eq]
    exact e
  intro v w e
  exact alphabet.insertion₂ (hl w) (hi w) e

theorem upper_grade (x : Word A) (m : M) (E : Families M) :
    I.model.colors x ⟨m,E,⟨H M,Nat.lt_succ_self _⟩⟩ ↔ I.μ x=m ∧ E ≤ I.model.Qval x := by
  constructor
  · intro h
    exact ⟨h.1,truth_bound _ _ _ I.model.law₂ I.model.mul I.model.fibers h⟩
  rintro ⟨rfl,h⟩
  exact top_truth _ _ _ I.model.mul I.model.fibers (I.model.upper_full (precision A)) _ h

theorem exact_preorder :
    ∃ (X : Type) (_ : Finite X) (G : Frame X (Color M)) (σ : Word A → X),
      (I.model.lo.frame I.model.colors).Exact G ∧ (∀ x, ∃ a, G.allows x a) ∧
      G.Weakening Color.below ∧ I.model.Projection G σ ∧
      (∀ x y, G.rel x y → G.rel y x → x=y) := by
  obtain ⟨X,f,G,σ,ex,perm,w,m,s,p,k⟩ := true_frame _ _ _ I.model.lo I.model.mul
    I.model.fibers (I.model.upper_full (precision A))
  exact ⟨X,f,G,σ,ex,perm,w,⟨m,s,p⟩,k⟩

theorem full_table {X : Type} {G : Frame X (Color M)} {σ : Word A → X}
    (proj : I.model.Projection G σ) (K : ℕ)
    {x : Word A} {a : Color M} (h : I.model.colors x a) :
    Table I.model.atoms I.alph G K a (I.model.Pval K x) :=
  I.model.complete_table proj (I.model.upper_full (precision A))
    (I.model.lower_full (precision A) K) h

theorem realization {X : Type} [Fintype X] {G : Frame X (Color M)} {K : ℕ}
    (had : admissible G K) (cons : consistent G (Table I.model.atoms I.alph G K))
    {a L} (h : Table I.model.atoms I.alph G K a L)
    {r : Request M} (hr : served a L r) :
    ∃ x, realizes alphabet.P₁.compare alphabet.P₂.compare I.μ x r := by
  obtain ⟨_,pow⟩ := I.powers
  exact I.model.sound_table pow had.2.2.2.2.1 cons a L h r hr

theorem sound {X : Type} [Fintype X] {G : Frame X (Color M)} {K : ℕ} {U : Set M}
    (cert : certificate I.model.atoms I.alph G K U) :
    Pointlike alphabet.P₂.compare I.μ U := by
  obtain ⟨_,pow⟩ := I.powers
  exact I.model.sound_query pow cert

theorem complete {U : Set M} (hn : U.Nonempty) (h : Pointlike alphabet.P₂.compare I.μ U) :
    hasCertificate I.model.atoms I.alph U :=
  I.model.certificate_exists (I.model.upper_full (precision A))
    (fun K _ => I.model.lower_full (precision A) K) hn h

theorem certificate_test {U : Set M} (hn : U.Nonempty) :
    Pointlike alphabet.P₂.compare I.μ U ↔ hasCertificate I.model.atoms I.alph U := by
  obtain ⟨_,pow⟩ := I.powers
  exact I.model.certificate_characterization (precision A) pow hn

theorem chain_test (U : Set M) :
    Pointlike alphabet.P₂.compare I.μ U ↔
      ∀ l : List M, (∀ s ∈ l, s ∈ U) → ∃ x, alphabet.P₂.compare.spells I.μ x l :=
  alphabet.P₂.compare.point_chains I.μ (fun m => (I.fiber m).isClosed) U

theorem parallel_spec {U : Set M} (hn : U.Nonempty) (yes no : ℕ → Bool)
    (pos : (∃ n, yes n=true) ↔ hasCertificate I.model.atoms I.alph U)
    (neg : (∃ n, no n=true) ↔ ∃ f, ¬alphabet.P₂.commonCell word I.μ U f) :
    ∃ stop, search yes no stop = true ↔ Pointlike alphabet.P₂.compare I.μ U := by
  obtain ⟨_,pow⟩ := I.powers
  exact I.model.parallel_search alphabet.P₂ rfl I.fiber (I.model.upper_full (precision A))
    (fun K _ => I.model.lower_full (precision A) K) pow hn yes no pos neg

omit [Finite A] in
theorem clopen_recognized (V : Set M) : IsClopen (I.μ ⁻¹' V) := by
  have e : I.μ ⁻¹' V=⋃ m : V, {x | I.μ x=m.val} := by
    ext x
    constructor
    · exact fun h => mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩
    intro h
    obtain ⟨m,hm⟩ := mem_iUnion.mp h
    change I.μ x ∈ V
    exact (show I.μ x=m.val from hm).symm ▸ m.property
  rw [e]
  exact ⟨isClosed_iUnion_of_finite (fun i => (I.fiber i).isClosed),
    isOpen_iUnion (fun i => (I.fiber i).isOpen)⟩

theorem cover_iff {J : Type} (acc : Option J → Set M) :
    alphabet.P₂.Covers word (I.μ ⁻¹' acc none) (fun j => I.μ ⁻¹' acc (some j)) ↔
    ¬∃ f : Option J → M, (∀ i, f i ∈ acc i) ∧ hasCertificate I.model.atoms I.alph (range f) := by
  rw [alphabet.P₂.covering_iff word dense _ _ (I.clopen_recognized _)
    (fun _ => I.clopen_recognized _),alphabet.P₂.common_labels I.μ acc]
  exact not_congr (exists_congr fun f => and_congr_right fun _ =>
    I.certificate_test ⟨f none,none,rfl⟩)

end Input
end Free
end Covering
