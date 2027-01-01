module

public import Covering.Point

@[expose] public section
open Set
namespace Covering

variable {M W : Type}

def Families (M : Type) := {E : Set (Set M) //
  (∀ S ∈ E, S.Nonempty) ∧ (∀ S ∈ E, ∀ T : Set M, T.Nonempty → T ⊆ S → T ∈ E)}

namespace Families

instance [Finite M] : Finite (Families M) := by unfold Families; infer_instance
instance : PartialOrder (Families M) := by unfold Families; infer_instance

def down (S : Set M) : Families M :=
  ⟨{T | T.Nonempty ∧ T ⊆ S},fun _ h => h.1,fun _ h _ hn hs => ⟨hn,hs.trans h.2⟩⟩

theorem down_le {S : Set M} {E : Families M} (h : S ∈ E.val) : down S ≤ E :=
  fun T ht => E.property.2 _ h T ht.1 ht.2

variable [Monoid M]

def times (E F : Families M) : Families M :=
  ⟨familyMul E.val F.val,fun _ h => h.1,by
    rintro S ⟨_,U,hu,V,hv,h⟩ T ht hts
    exact ⟨ht,U,hu,V,hv,hts.trans h⟩⟩

theorem whole {E F : Families M} {U V : Set M} (h : U ∈ E.val) (k : V ∈ F.val) :
    setMul U V ∈ (times E F).val := by
  obtain ⟨i,hi⟩ := E.property.1 U h
  obtain ⟨j,hj⟩ := F.property.1 V k
  exact ⟨⟨i*j,i,hi,j,hj,rfl⟩,U,h,V,k,Subset.rfl⟩

theorem times_assoc (E F G : Families M) : times (times E F) G = times E (times F G) := by
  apply Subtype.ext
  ext S
  constructor
  · rintro ⟨hn,A,⟨_,U,hu,V,hv,hA⟩,T,ht,h⟩
    refine ⟨hn,U,hu,setMul V T,whole hv ht,?_⟩
    intro m hm
    obtain ⟨a,ha,b,hb,rfl⟩ := h hm
    obtain ⟨i,hi,j,hj,rfl⟩ := hA ha
    exact ⟨i,hi,j*b,⟨j,hj,b,hb,rfl⟩,(mul_assoc _ _ _).symm⟩
  rintro ⟨hn,U,hu,A,⟨_,V,hv,T,ht,hA⟩,h⟩
  refine ⟨hn,setMul U V,whole hu hv,T,ht,?_⟩
  intro m hm
  obtain ⟨i,hi,a,ha,rfl⟩ := h hm
  obtain ⟨j,hj,b,hb,rfl⟩ := hA ha
  exact ⟨i*j,⟨i,hi,j,hj,rfl⟩,b,hb,mul_assoc _ _ _⟩

theorem times_one (E : Families M) : times E (down {1}) = E := by
  apply Subtype.ext
  ext S
  constructor
  · rintro ⟨hn,U,hu,V,⟨_,hv⟩,h⟩
    apply E.property.2 _ hu S hn
    intro m hm
    obtain ⟨i,hi,j,hj,rfl⟩ := h hm
    rw [show j = 1 from hv hj,mul_one]
    exact hi
  intro h
  exact ⟨E.property.1 _ h,S,h,{1},⟨singleton_nonempty _,Subset.rfl⟩,
    fun i hi => ⟨i,hi,1,rfl,mul_one _⟩⟩

theorem one_times (E : Families M) : times (down {1}) E = E := by
  apply Subtype.ext
  ext S
  constructor
  · rintro ⟨hn,U,⟨_,hu⟩,V,hv,h⟩
    apply E.property.2 _ hv S hn
    intro m hm
    obtain ⟨i,hi,j,hj,rfl⟩ := h hm
    rw [show i = 1 from hu hi,one_mul]
    exact hj
  intro h
  exact ⟨E.property.1 _ h,{1},⟨singleton_nonempty _,Subset.rfl⟩,S,h,
    fun i hi => ⟨1,rfl,i,hi,one_mul _⟩⟩

instance : Monoid (Families M) where
  mul := times
  one := down {1}
  mul_assoc := times_assoc
  mul_one := times_one
  one_mul := one_times

theorem mul_mono {E F G K : Families M} (h : E ≤ F) (k : G ≤ K) : E*G ≤ F*K := by
  rintro S ⟨hn,U,hu,V,hv,hs⟩
  exact ⟨hn,U,h hu,V,k hv,hs⟩

end Families

variable [TopologicalSpace W]

def upper (R : Comparison W) (μ : W → M) (x : W) : Families M :=
  ⟨Q R μ x,fun _ h => h.1,by
    rintro S ⟨_,u,h,hs⟩ T hn ht
    exact ⟨hn,u,h,fun t h' => hs t (ht h')⟩⟩

theorem upper_mul [Mul W] [ContinuousMul W] [CompactSpace W] [Monoid M] {R : Comparison W}
    (law : ProductLaws R) (μ : W → M) (hm : ∀ a b, μ (a*b) = μ a * μ b) (x y : W) :
    upper R μ (x*y) = upper R μ x * upper R μ y :=
  Subtype.ext (Q_product law μ hm x y)

theorem upper_atom (R : Comparison W) (μ : W → M) {x : W} (hx : ∀ y, R.rel x y → y=x) :
    upper R μ x = Families.down {μ x} := by
  apply Subtype.ext
  ext S
  constructor
  · rintro ⟨hn,u,hu,h⟩
    refine ⟨hn,?_⟩
    intro s hs
    obtain ⟨y,rfl,hy⟩ := h s hs
    rw [hx y (R.trans hu hy.1)]
    rfl
  rintro ⟨hn,h⟩
  exact ⟨hn,x,R.refl _,fun _ hs => ⟨x,(show _ = μ x from h hs).symm,R.same_refl _⟩⟩

theorem upper_closed [CompactSpace W] [T2Space W] (R : Comparison W)
    (μ : W → M) (hf : ∀ s, IsClosed {x | μ x = s}) (E : Families M) :
    IsClosed {x | E ≤ upper R μ x} := by
  change IsClosed {x | ∀ ⦃S⦄, S ∈ E.val → S ∈ Q R μ x}
  exact closed_all fun S => closed_all fun _ => Q_closed R μ hf S

end Covering
