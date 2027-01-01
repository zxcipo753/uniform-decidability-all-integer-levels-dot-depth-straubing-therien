module

public import Covering.Quotient
public import Covering.Apply

@[expose] public section
open Set
namespace Covering
variable {W B D : Type} [Monoid W] [TopologicalSpace W] [Monoid B] [Monoid D]

def bounded (R : Precision W) (d : ℕ) (F : W × B → D → Prop) (A : Set ((W × B) × D)) :=
  ∃ n, ∀ x ∈ A, forest R d F n x.1 x.2

theorem single_tag (R : Precision W) (d : ℕ) (F : W × B → D → Prop)
    {U : Set ((W × B) × D)} (h : bounded R d F U)
    (tag : ∀ x ∈ U, ∀ y ∈ U, R.tag d x * R.tag d y=R.tag d x ∧ R.tag d x=R.tag d y) :
    bounded R d F (plus U) := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n+1,?_⟩
  intro x hx
  change Plus (· ∈ U) x at hx
  have ne : U.Nonempty := by
    cases hx with
    | one h | cons h _ => exact ⟨_,h⟩
  obtain ⟨u,hu⟩ := ne
  have eq := (R.tag_eq d (x := u) (y := u*u)).mp
    (by rw [R.tag_mul]; exact (tag _ hu _ hu).1.symm)
  have run (y) (hy : Plus (· ∈ U) y) : u.2=y.2 ∧ Plus (fun z =>
      sameTag R d u.1 z ∧ forest R d F n z u.2) y.1 := by
    have letter (z) (hz : z ∈ U) : u.2=z.2 ∧ sameTag R d u.1 z.1 ∧ forest R d F n z.1 u.2 := by
      obtain ⟨ht,he⟩ := (R.tag_eq d).mp (tag _ hu _ hz).2
      exact ⟨he,ht,he.symm ▸ hn _ hz⟩
    induction hy with
    | one h =>
      obtain ⟨he,h⟩ := letter _ h
      exact ⟨he,.one h⟩
    | cons h _ ih =>
      obtain ⟨he,h⟩ := letter _ h
      exact ⟨eq.2.trans (congrArg₂ (· * ·) he ih.1),.cons h ih.2⟩
  obtain ⟨e,r⟩ := run x hx
  rw [← e,forest]
  exact Or.inr (Or.inr ⟨u.1,eq.1,eq.2.symm,r⟩)

def forestScheme (R : Precision W) (d : ℕ) (F : W × B → D → Prop) :
    Scheme ((W × B) × D) ((R.Factor d × B) × D) where
  tag := R.tag d
  hom := R.tag_mul d
  good := bounded R d F
  sub := by
    rintro U V ⟨n,hn⟩ h
    exact ⟨n,fun x hx => hn _ (h hx)⟩
  union := by
    rintro U V ⟨m,hm⟩ ⟨n,hn⟩
    exact ⟨max m n,fun x hx => hx.elim (fun hu => forest_mono R (le_max_left _ _) (hm x hu))
      (fun hv => forest_mono R (le_max_right _ _) (hn x hv))⟩
  mul := by
    rintro U V ⟨m,hm⟩ ⟨n,hn⟩
    refine ⟨max m n+1,?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    rw [forest]
    exact Or.inr (Or.inl ⟨_,_,_,_,forest_mono R (le_max_left _ _) (hm _ hx),
      forest_mono R (le_max_right _ _) (hn _ hy),rfl,rfl⟩)
  repeatable := single_tag R d F

theorem factorization_forest [CompactSpace W] (R : Precision W)
    (B D : Type) [Monoid B] [Monoid D] [Finite B] [Finite D] : Simon R B D := by
  intro d F
  let U := {x : (W × B) × D | F x.1 x.2}
  have start : bounded R d F U := ⟨0,fun _ h => h⟩
  have h : bounded R d F (plus U) := (forestScheme R d F).bound U start
  obtain ⟨n,hn⟩ := h
  refine ⟨n,?_⟩
  intro x hx
  have chosen : ∃ e, (x,e) ∈ plus U := by
    induction hx with
    | one h =>
      obtain ⟨e,he⟩ := h
      exact ⟨e,.one he⟩
    | cons h _ ih =>
      obtain ⟨e,he⟩ := h
      obtain ⟨b,hb⟩ := ih
      exact ⟨e*b,Plus.cons (x := (_,e)) he hb⟩
  obtain ⟨e,he⟩ := chosen
  exact ⟨e,hn (x,e) he⟩

variable [CompactSpace W] [T2Space W] [FirstCountableTopology W] [ContinuousMul W]

theorem enlargement [Finite B] [Finite D] [PartialOrder D] (S : Data W B D) :
    FullAt (fullAlgebra D) S.F S.P (Nat.card (B × D)) :=
  S.two_precisions (factorization_forest S.R B D)

namespace Setting
variable {A M : Type} [Finite A] [Monoid M] [Finite M] (S : Setting A W M)

theorem upper_full (R : Precision W) : upperFull S.D S.hi S.μ :=
  S.first_application R (factorization_forest R _ _)

theorem lower_full (R : Precision W) (K : ℕ) : S.lowerFull K :=
  S.second_application R K (factorization_forest R _ _)

theorem certificate_characterization (R : Precision W)
    {ω : W → W} (power : S.Powers ω) {U : Set M} (hn : U.Nonempty) :
    Pointlike S.hi S.μ U ↔ hasCertificate S.atoms S.alph U :=
  S.pointlike_iff R (factorization_forest R _ _) (fun _ => factorization_forest R _ _) power hn

end Setting
end Covering
