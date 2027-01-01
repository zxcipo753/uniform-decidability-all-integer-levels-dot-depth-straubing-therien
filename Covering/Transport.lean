module

public import Covering.Two
public import Covering.Decision

@[expose] public section
open Set
namespace Covering
variable {W B D E : Type} [TopologicalSpace W] [Monoid W] [Monoid B]
  [Monoid D] [PartialOrder D] [PartialOrder E]

theorem stages_transport {J : Algebra E} {F : W → B → Prop} {P : W → D} {Q : W → E}
    (f : D → E) (mem : ∀ d, f d ∈ J.carrier) (mono : Monotone f)
    (mul : ∀ i j, f (i*j)=J.mul (f i) (f j)) (hq : ∀ x, f (P x)=Q x)
    {n : ℕ} {w b d} (h : stages (fullAlgebra D) F P n w b d) :
    stages J F Q n w b (f d) := by
  have lift (T : W → B → E → Prop) (ht : Saturated J T) :
      Saturated (fullAlgebra D) (fun x c i => T x c (f i)) := by
    refine ⟨fun _ _ => ht.closed _ _,?_,fun hx _ le => ht.down hx (mem _) (mono le)⟩
    intro x y i j a b ha hb
    change T _ _ (f (a*b))
    rw [mul]
    exact ht.mul ha hb
  induction n generalizing w b d with
  | zero =>
    rw [stages] at h ⊢
    intro T ht hb
    apply h _ (lift T ht)
    rintro x c e ⟨hx,_,he⟩
    exact hb x c _ ⟨hx,mem _,(mono he).trans_eq (hq x)⟩
  | succ n ih =>
    rw [stages] at h ⊢
    intro T ht hb
    apply h _ (lift T ht)
    rintro x c e (hx|⟨hw,hi,i,hi',hid,rfl⟩)
    · exact hb _ _ _ (Or.inl (ih hx))
    refine hb _ _ _ (Or.inr ⟨hw,hi,f i,ih hi',?_,?_⟩)
    · rw [← mul]
      exact congrArg f hid
    change f (i*P x*i) = _
    rw [mul,mul,hq]

theorem stages_raise {J : Algebra E} {F : W → B → Prop} {P : W → E}
    {i j w b e} (h : stages J F P i w b e) (le : i ≤ j) :
    stages J F P j w b e := by
  induction le with
  | refl => exact h
  | step _ ih => exact fun _ _ base => base _ _ _ (Or.inl ih)

variable {M A : Type} [Monoid M]

theorem lower_mono {L G N K : Lower M} (le : L ⊆ G) (lk : N ⊆ K) :
    timesLower L N ⊆ timesLower G K := by
  rintro t ⟨u,hu,v,hv,j⟩
  exact ⟨u,le hu,v,lk hv,j⟩

namespace Setting
variable (S : Setting A W M)

def RangeP (K : ℕ) := range (S.Pval K)

instance (K) : PartialOrder (S.RangeP K) := by unfold RangeP; infer_instance

def imageP (K : ℕ) (w : W) : S.RangeP K := ⟨S.Pval K w,w,rfl⟩

theorem image_valid {K} (i : S.RangeP K) : valid K i.val := by
  obtain ⟨x,h⟩ := i.property
  rw [← h]
  exact S.valid_P K x

theorem image_card [Finite M] (K : ℕ) :
    Nat.card ((M × Families M) × S.RangeP K) ≤
      Nat.card ((M × Families M) × {L : Lower M // valid K L}) := by
  let : Finite {L : Lower M // valid K L} := finite_lower K
  exact Nat.card_le_card_of_injective
    (fun i => (i.1,⟨i.2.val,S.image_valid i.2⟩)) fun _ _ h =>
      Prod.ext (congrArg (fun p : (M × Families M) × {L : Lower M // valid K L} => p.1) h)
        (Subtype.ext (congrArg (fun p : (M × Families M) × {L : Lower M // valid K L} => p.2.val) h))

instance [Finite M] (K : ℕ) : Finite (S.RangeP K) := by
  let : Finite {L : Lower M // valid K L} := finite_lower K
  exact Finite.of_injective (fun i => (⟨i.val,S.image_valid i⟩ : {L : Lower M // valid K L}))
    fun _ _ h => Subtype.ext (congrArg (fun p : {L : Lower M // valid K L} => p.val) h)

variable [Finite M] [FirstCountableTopology W] [T2Space W] [CompactSpace W] [ContinuousMul W]

def imageMul {K : ℕ} (a b : S.RangeP K) : S.RangeP K :=
  ⟨timesLower a.val b.val,by
    obtain ⟨x,hx⟩ := a.property
    obtain ⟨y,hy⟩ := b.property
    exact ⟨x*y,by rw [S.P_mul,hx,hy]⟩⟩

theorem image_mul (K : ℕ) (x y : W) :
    S.imageMul (S.imageP K x) (S.imageP K y) = S.imageP K (x*y) :=
  Subtype.ext (S.P_mul K x y).symm

omit [Finite M] [FirstCountableTopology W] [T2Space W] [CompactSpace W] [ContinuousMul W] in
theorem image_surj {K} (i : S.RangeP K) : ∃ x, S.imageP K x=i := by
  obtain ⟨x,hx⟩ := i.property
  exact ⟨x,Subtype.ext hx⟩

instance (K) : Monoid (S.RangeP K) where
  mul := S.imageMul
  one := S.imageP K 1
  mul_assoc a b c := by
    obtain ⟨x,rfl⟩ := S.image_surj a
    obtain ⟨y,rfl⟩ := S.image_surj b
    obtain ⟨z,rfl⟩ := S.image_surj c
    change S.imageMul (S.imageMul _ _) _ = S.imageMul _ (S.imageMul _ _)
    rw [S.image_mul,S.image_mul,S.image_mul,S.image_mul,mul_assoc]
  mul_one a := by
    obtain ⟨x,rfl⟩ := S.image_surj a
    exact (S.image_mul K x 1).trans (by rw [mul_one])
  one_mul a := by
    obtain ⟨x,rfl⟩ := S.image_surj a
    exact (S.image_mul K 1 x).trans (by rw [one_mul])

end Setting
end Covering
