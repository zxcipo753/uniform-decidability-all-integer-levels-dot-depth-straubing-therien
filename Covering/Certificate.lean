module

public import Covering.Complete
public import Covering.Sound
public import Covering.Boolean
public import Covering.Insertion

@[expose] public section
open Set Filter Topology
namespace Covering
variable {A B M W : Type}

theorem finite_lists (U : Set A) (hu : U.Finite) (n : ℕ) :
    {l : List A | l.length ≤ n ∧ ∀ i ∈ l, i ∈ U}.Finite := by
  induction n with
  | zero =>
    exact (finite_singleton []).subset fun l hl =>
      List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl.1)
  | succ n ih =>
    refine (((hu.prod ih).image (fun p => p.1::p.2)).insert []).subset ?_
    rintro (_|⟨a,l⟩) h
    · exact mem_insert _ _
    have e : l.length + 1 ≤ n+1 := h.1
    exact mem_insert_of_mem _ ⟨(a,l),⟨h.2 a List.mem_cons_self,Nat.le_of_succ_le_succ e,
      fun i hi => h.2 i (List.mem_cons_of_mem _ hi)⟩,rfl⟩

theorem finite_trees [Finite B] (n : ℕ) : {t : Tree B | vertices t ≤ n}.Finite := by
  induction n with
  | zero =>
    apply finite_empty.subset
    rintro ⟨b,l⟩ (h : vertices _ ≤ 0)
    rw [vertices_node] at h
    omega
  | succ n ih =>
    refine ((finite_univ (α := B) |>.prod (finite_lists _ ih n)).image
      (fun p => Tree.node p.1 p.2)).subset ?_
    rintro ⟨b,l⟩ (h : vertices _ ≤ n+1)
    rw [vertices_node] at h
    have e : (l.map vertices).sum ≤ n := by omega
    refine ⟨(b,l),⟨mem_univ _,?_,?_⟩,rfl⟩
    · have le := List.length_le_sum_of_one_le (l.map vertices) fun i hi => by
        obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp hi
        rw [vertices_node]
        omega
      simpa only [List.length_map] using le.trans e
    exact fun i hi => (budget_mem vertices hi).trans e

variable [Monoid M]

omit [Monoid M] in
theorem finite_lower [Finite M] (K : ℕ) : Finite {L : Lower M // valid K L} := by
  have f := (finite_trees (B := Set (Color M)) K).powerset
  exact (f.subset (t := {L : Lower M | valid K L}) fun _ h _ ht => (h.1 _ ht).1).to_subtype

def hasCertificate (atoms : Set M) (alph : M → Set A) (U : Set M) :=
  ∃ (X : Type) (_ : Fintype X) (G : Frame X (Color M)) (K : ℕ), certificate atoms alph G K U

namespace Setting
variable [Monoid W] [TopologicalSpace W] [T2Space W] [CompactSpace W]
variable [FirstCountableTopology W] [ContinuousMul W] (S : Setting A W M)

theorem power_laws (ω : W → W)
    (lim : ∀ w, Tendsto (fun n : ℕ => w ^ n.factorial) atTop (𝓝 (ω w)))
    (idem : ∀ w, ω w*ω w=ω w)
    (T₁ T₂ : Tests W) (eq₁ : S.lo=T₁.compare) (eq₂ : S.hi=T₂.compare)
    (R₀ : Comparison W) (eq₀ : ∀ v w, R₀.rel v w ↔ S.alph (S.μ v)=S.alph (S.μ w))
    (mul₀ : ∀ {a b c d}, R₀.rel a b → R₀.rel c d → R₀.rel (a*c) (b*d))
    (one : ∀ x, R₀.rel x 1 → x=1)
    (p₁ : ∀ U ∈ T₁.sets, Polynomial (fun a => S.D.word [a]) R₀ U)
    (p₂ : ∀ U ∈ T₂.sets, Polynomial (fun a => S.D.word [a]) S.lo U) : S.Powers ω := by
  refine ⟨lim,?_,?_⟩
  · intro v w h
    rw [eq₁]
    exact insertion S.D R₀ mul₀ one T₁ p₁ (lim w) (idem w) ((eq₀ _ _).mpr h)
  intro v w h
  rw [eq₂]
  exact insertion S.D S.lo S.law₁.mul
    (fun x hx => one x ((eq₀ _ _).mpr (S.alphabet x 1 hx))) T₂ p₂ (lim w) (idem w) h

variable [Finite M]

theorem certificate_exists (hi : upperFull S.D S.hi S.μ) (lo : ∀ K, 0 < K → S.lowerFull K)
    {U : Set M} (hn : U.Nonempty) (hp : Pointlike S.hi S.μ U) :
    hasCertificate S.atoms S.alph U := by
  classical
  obtain ⟨X,fin,G,σ,ex,perm,weak,mono,same,push,anti⟩ :=
    true_frame S.D S.hi S.μ S.lo S.mul S.fibers hi
  let _ : Fintype X := Fintype.ofFinite X
  let size (s : X) := vertices (decorated G (unroll G (Fintype.card X) s))
  obtain ⟨k,hk⟩ := (finite_range size).bddAbove
  have had : admissible G (k+1) := ⟨⟨σ 1⟩,Nat.succ_pos _,perm,weak,anti,
    fun s => (show size s ≤ k from hk ⟨s,rfl⟩).trans (Nat.le_succ k)⟩
  exact ⟨X,inferInstance,G,k+1,S.complete_query (σ := σ) ⟨mono,same,push⟩
    hi (lo _ (Nat.succ_pos _)) had ex hn hp⟩

theorem certificate_iff (hi : upperFull S.D S.hi S.μ) (lo : ∀ K, 0 < K → S.lowerFull K)
    {ω : W → W} (pow : S.Powers ω) {U : Set M} (hn : U.Nonempty) :
    hasCertificate S.atoms S.alph U ↔ Pointlike S.hi S.μ U := by
  refine ⟨?_,S.certificate_exists hi lo hn⟩
  rintro ⟨X,inst,G,K,h⟩
  exact S.sound_query pow h

end Setting
end Covering
