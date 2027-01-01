module

public import Covering.Domain

@[expose] public section
open Set
namespace Covering
variable {M X A : Type} [Monoid M]

def atomColor (m : M) (a : Color M) :=
  a.label=m ∧ a.upper ≤ Families.down {m}

def allColors (L : Lower M) (p : Color M → Prop) :=
  ∀ t ∈ L, everywhere (fun U => U.Nonempty ∧ ∀ a ∈ U, p a) t

def joint (G : Frame X (Color M)) (a : Color M) (L : Lower M) (Z : Families M) :=
  ∀ S ∈ Z.val, ∀ s ∈ S, ∃ v p, G.rel v p ∧ G.allows v (Color.top s S) ∧
    G.allows p a ∧ ∀ t ∈ L, maps G p t

/-- Finite derivations. The guess occurs in the rule tests, independently
of the later consistency condition. -/
inductive Table (atoms : Set M) (alph : M → Set A) (G : Frame X (Color M)) (K : ℕ) :
    Color M → Lower M → Prop
  | atom {a L m} (hm : m ∈ atoms) (h : atomColor m a) (hv : valid K L)
      (hc : allColors L (atomColor m)) : Table atoms alph G K a L
  | mul {a b c L N} (hb : Table atoms alph G K b L) (hc : Table atoms alph G K c N)
      (he : Color.product a b c) : Table atoms alph G K a (timesLower L N)
  | relax {a b L N} (h : Table atoms alph G K a L)
      (hb : b.label=a.label) (hl : a.level ≤ b.level) (he : b.upper ≤ a.upper)
      (hn : valid K N) (hs : N ⊆ L) : Table atoms alph G K b N
  | lower {a L Z} (h : Table atoms alph G K a L)
      (hm : a.label*a.label=a.label) (he : a.upper*a.upper=a.upper) (hl : timesLower L L=L)
      (hv : valid K Z) (hf : ∀ t ∈ Z, ∃ s, maps G s t)
      (ha : allColors Z (fun b => alph b.label=alph a.label)) :
      Table atoms alph G K a (timesLower (timesLower L Z) L)
  | upper {a L Z} (h : Table atoms alph G K a L)
      (hm : a.label*a.label=a.label) (he : a.upper*a.upper=a.upper) (hl : timesLower L L=L)
      (hj : joint G a L Z) (hs : a.level.val+1 < H M + 1) :
      Table atoms alph G K ⟨a.label,a.upper*Z*a.upper,⟨a.level.val+1,hs⟩⟩ L

def admissible [Fintype X] (G : Frame X (Color M)) (K : ℕ) :=
  Nonempty X ∧ 0 < K ∧ (∀ s, ∃ a, G.allows s a) ∧ G.Weakening Color.below ∧
    (∀ i j, G.rel i j → G.rel j i → i=j) ∧
    ∀ s, vertices (decorated G (unroll G (Fintype.card X) s)) ≤ K

def certificate [Fintype X] (atoms : Set M) (alph : M → Set A)
    (G : Frame X (Color M)) (K : ℕ) (S : Set M) :=
  admissible G K ∧ consistent G (Table atoms alph G K) ∧
    S.Nonempty ∧ ∃ a L, Table atoms alph G K a L ∧ S ∈ a.upper.val

def chain : M → List M → Tree M
  | m, [] => .node m []
  | m, n::l => .node m [chain n l]

omit [Monoid M] in
theorem chain_supported {S : Set M} (m : M) (l : List M) (h : ∀ i ∈ m::l, i ∈ S) :
    contained S (chain m l) := by
  induction l generalizing m with
  | nil => simp [chain,contained,h m List.mem_cons_self]
  | cons n l ih =>
    rw [chain,contained]
    refine ⟨h m List.mem_cons_self,?_⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ih n fun i hi => h i (List.mem_cons_of_mem _ hi)

variable {W : Type} [TopologicalSpace W]

def upperReal (R : Comparison W) (μ : W → M) (x : W) : Tree M → Prop
  | .node m l => ∃ y, R.rel x y ∧ μ y=m ∧ ∀ t ∈ l, upperReal R μ y t

def realizes (R₁ R₂ : Comparison W) (μ : W → M) (x : W) : Request M → Prop
  | .node a l => μ x=a.label ∧ (∀ t ∈ a.forest, upperReal R₂ μ x t) ∧
      ∀ t ∈ l, ∃ y, R₁.rel x y ∧ realizes R₁ R₂ μ y t

omit [Monoid M] in
theorem chain_spells (R : Comparison W) (μ : W → M) {x : W} {m : M} {l : List M}
    (h : upperReal R μ x (chain m l)) : R.spells μ x (m::l) := by
  induction l generalizing x m with
  | nil =>
    rw [chain,upperReal] at h
    obtain ⟨y,hy,hm,_⟩ := h
    exact ⟨y,hy,hm,trivial⟩
  | cons n l ih =>
    rw [chain,upperReal] at h
    obtain ⟨y,hy,hm,ht⟩ := h
    exact ⟨y,hy,hm,ih (ht _ List.mem_cons_self)⟩

theorem sound_of_realization [Fintype X] [Nonempty W] [CompactSpace W] [T2Space W]
    {atoms : Set M} {alph : M → Set A} {G : Frame X (Color M)} {K : ℕ}
    (R₁ R₂ : Comparison W) (μ : W → M) (hf : ∀ m, IsClosed {w | μ w=m})
    (sound : consistent G (Table atoms alph G K) →
      ∀ a L, Table atoms alph G K a L → ∀ r, served a L r → ∃ x, realizes R₁ R₂ μ x r)
    {S : Set M} (h : certificate atoms alph G K S) : Pointlike R₂ μ S := by
  obtain ⟨_,hc,_,a,L,ht,hs⟩ := h
  apply (R₂.point_chains μ hf S).mpr
  rintro (_|⟨m,l⟩) hl
  · exact ⟨Classical.arbitrary W,trivial⟩
  let r : Request M := .node ⟨a.label,a.level,[chain m l]⟩ []
  have support : served a L r := by
    unfold r
    rw [served]
    refine ⟨⟨rfl,rfl,?_⟩,by simp⟩
    intro t hmem
    obtain rfl := List.mem_singleton.mp hmem
    exact ⟨S,hs,chain_supported _ _ hl⟩
  obtain ⟨x,hx⟩ := sound hc a L ht r support
  unfold r at hx
  rw [realizes] at hx
  exact ⟨x,chain_spells R₂ μ (hx.2.1 _ List.mem_cons_self)⟩

end Covering
