module

public import Covering.Certificate

@[expose] public section
open Set
namespace Covering
variable {W A M : Type} [TopologicalSpace W]

namespace Tests

variable (T : Tests W)

def equalTest (i : T.sets) (x y : W) : Prop := x ∈ i.val ↔ y ∈ i.val

theorem clopen_equal (i : T.sets) {B : Type} [TopologicalSpace B] {f g : B → W}
    (hf : Continuous f) (hg : Continuous g) : IsClopen {x | T.equalTest i (f x) (g x)} := by
  have a := (T.clopen i.val i.property).preimage hf
  have b := (T.clopen i.val i.property).preimage hg
  have e : {x | T.equalTest i (f x) (g x)} =
      (f ⁻¹' i.val ∩ g ⁻¹' i.val) ∪ ((f ⁻¹' i.val)ᶜ ∩ (g ⁻¹' i.val)ᶜ) := by
    ext x
    simp only [equalTest,mem_ofPred_eq,mem_union,mem_inter_iff,mem_compl_iff,mem_preimage]
    tauto
  rw [e]
  exact (a.inter b).union (a.compl.inter b.compl)

def commonCell (word : List A → W) (μ : W → M) (U : Set M) (f : Finset T.sets) :=
  ∃ v : U → List A, (∀ i, μ (word (v i))=i.val) ∧
    ∀ j ∈ f, ∀ i k, T.equalTest j (word (v i)) (word (v k))

theorem finite_test_criterion [CompactSpace W] (word : List A → W) (hd : DenseRange word)
    (μ : W → M) (hf : ∀ m, IsClopen {x | μ x=m}) {U : Set M} (hn : U.Nonempty) :
    Pointlike T.compare μ U ↔ ∀ f, T.commonCell word μ U f := by
  classical
  constructor
  · rintro ⟨x,hx⟩ f
    have pick (i : U) : ∃ w, μ (word w)=i.val ∧ ∀ j ∈ f, T.equalTest j x (word w) := by
      obtain ⟨y,hy,he⟩ := hx i.val i.property
      have hc : IsClopen (⋂ j ∈ f, {z | T.equalTest j x z}) :=
        isClopen_biInter_finset fun j _ => T.clopen_equal j continuous_const continuous_id
      obtain ⟨w,hw,h'⟩ := hd.exists_mem_open ((hf i.val).isOpen.inter hc.isOpen)
        ⟨y,hy,mem_iInter₂.mpr fun j _ => (T.same_iff _ _).mp he j.val j.property⟩
      exact ⟨w,hw,mem_iInter₂.mp h'⟩
    choose v hv he using pick
    exact ⟨v,hv,fun j hj i k => (he i j hj).symm.trans (he k j hj)⟩
  intro h
  let K := {v : U → W | ∀ i, μ (v i)=i.val}
  have hc : IsClosed K := closed_all fun i => (hf i.val).isClosed.preimage (show Continuous (fun v : U → W => v i) from continuous_apply i)
  let D (j : T.sets) := {v : U → W | ∀ i k, T.equalTest j (v i) (v k)}
  have dc (j) : IsClosed (D j) := closed_all fun i => closed_all fun k =>
    (T.clopen_equal j (continuous_apply i) (continuous_apply k)).isClosed
  obtain ⟨v,hv,he⟩ := compact_choice hc dc fun f => by
    obtain ⟨w,hw,he⟩ := h f
    exact ⟨word ∘ w,hw,he⟩
  obtain ⟨s,hs⟩ := hn
  exact ⟨v ⟨s,hs⟩,fun i hi => ⟨v ⟨i,hi⟩,hv _,(T.same_iff _ _).mpr fun V hV =>
    he ⟨V,hV⟩ _ _⟩⟩

end Tests

/-- Search stages are paired. The stop proof is erased from the executable. -/
def firstStop (yes no : ℕ → Bool) (stop : ∃ n, yes n = true ∨ no n = true)
    (i : ℕ) (h : i ≤ Nat.find stop) : {n // yes n = true ∨ no n = true} :=
  if e : yes i = true ∨ no i = true then ⟨i,e⟩
  else firstStop yes no stop (i+1) (by
    have ne : i ≠ Nat.find stop := fun eq => e (eq.symm ▸ Nat.find_spec stop)
    omega)
termination_by Nat.find stop - i
decreasing_by
  have ne : i ≠ Nat.find stop := fun eq => e (eq.symm ▸ Nat.find_spec stop)
  omega

def search (yes no : ℕ → Bool) (stop : ∃ n, yes n = true ∨ no n = true) : Bool :=
  yes (firstStop yes no stop 0 (Nat.zero_le _)).val

theorem search_spec {P : Prop} {yes no : ℕ → Bool}
    (pos : (∃ n, yes n=true) ↔ P) (neg : (∃ n, no n=true) ↔ ¬P) :
    ∃ stop, search yes no stop = true ↔ P := by
  have stop : ∃ n, yes n=true ∨ no n=true := by
    by_cases h : P
    · obtain ⟨n,hn⟩ := pos.mpr h
      exact ⟨n,Or.inl hn⟩
    obtain ⟨n,hn⟩ := neg.mpr h
    exact ⟨n,Or.inr hn⟩
  refine ⟨stop,fun h => pos.mp ⟨_,h⟩,?_⟩
  intro h
  exact (firstStop yes no stop 0 (Nat.zero_le _)).property.resolve_right
    fun he => neg.mp ⟨_,he⟩ h

namespace Setting
variable [Monoid W] [T2Space W] [CompactSpace W] [FirstCountableTopology W] [ContinuousMul W]
variable [Monoid M] [Finite M] (S : Setting A W M)

theorem parallel_search (T : Tests W) (ht : S.hi = T.compare)
    (hf : ∀ m, IsClopen {w | S.μ w=m})
    (hi : upperFull S.D S.hi S.μ) (lo : ∀ K, 0 < K → S.lowerFull K)
    {ω : W → W} (pow : S.Powers ω) {U : Set M} (hn : U.Nonempty)
    (yes no : ℕ → Bool)
    (pos : (∃ n, yes n=true) ↔ hasCertificate S.atoms S.alph U)
    (neg : (∃ n, no n=true) ↔ ∃ f, ¬T.commonCell S.D.word S.μ U f) :
    ∃ stop, search yes no stop = true ↔ Pointlike S.hi S.μ U := by
  apply search_spec (pos.trans (S.certificate_iff hi lo pow hn))
  rw [neg,ht,T.finite_test_criterion S.D.word S.D.dense S.μ hf hn,not_forall]

end Setting
end Covering
