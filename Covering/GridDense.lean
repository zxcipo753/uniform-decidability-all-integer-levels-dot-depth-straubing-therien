module

public import Covering.GridRaw

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
noncomputable section

variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}
variable (J : Dictionary M c n)

theorem denseRecord (h : J.denseCode) (E : Finset J.Term) :
    ∀ᶠ w : Sizes in atTop, ∃ d : Piece M c n w,
      Presentation.dominates J.rel E (J.record d) ∧ Presentation.dominates J.rel (J.record d) E := by
  let a : J.Ideals := ⟨{t | ∃ u ∈ E, J.rel t u},by
    rintro x y m ⟨z,hz,k⟩
    exact ⟨z,hz,trans_of J.rel m k⟩⟩
  have each (t : J.Term) (ht : t ∈ E) :
      ∀ᶠ w : Sizes in atTop, ∃ u ∈ J.record (J.readAt a w), J.rel t u := by
    filter_upwards [J.denseTerm h t,wide n (vertices t)] with w m sz
    obtain ⟨u,ne,le,ge,e⟩ := m
    have mem : u ∈ (J.readAt a w).val := ⟨e.trans_le sz,ne,t,ht,ge⟩
    exact ⟨_,(Set.Finite.mem_toFinset _).mpr ⟨u,mem,rfl⟩,le⟩
  filter_upwards [eventually_finite E _ each] with w m
  refine ⟨J.readAt a w,m,?_⟩
  intro i hi
  obtain ⟨u,hu,rfl⟩ := (Set.Finite.mem_toFinset _).mp hi
  exact hu.2.2

theorem unmerge (a : Raw J.grow.Y J.grow.X.sort) :
    ∃ b i E, J.merge b i E=a := by
  classical
  obtain ⟨⟨m,i⟩,s⟩ := a
  have l := s.finite_toSet.preimage (Sum.inl_injective (β := J.Term)).injOn
  have r := s.finite_toSet.preimage (Sum.inr_injective (α := J.X.sort)).injOn
  refine ⟨(m,l.toFinset),i,r.toFinset,Prod.ext rfl ?_⟩
  change l.toFinset.image Sum.inl ∪ r.toFinset.image Sum.inr = s
  ext z
  cases z <;> simp <;> rfl

theorem grow_dense (h : J.denseCode) : J.grow.denseCode := by
  intro a
  obtain ⟨b,i,E,rfl⟩ := J.unmerge a
  filter_upwards [h b,J.denseRecord h E] with w m d
  obtain ⟨x,l,r⟩ := m
  obtain ⟨z,s,t⟩ := d
  exact ⟨⟨(x.tag,i),(x.data,z)⟩,(J.merged _ _ _ _ _ _).mpr ⟨l,rfl,s⟩,
    (J.merged _ _ _ _ _ _).mpr ⟨r,rfl,t⟩⟩

theorem codes_full (M : Type) [Monoid M] [Finite M] (c : Sizes) (n : ℕ) :
    (all M c n).denseCode := by
  induction n with
  | zero =>
    intro a
    exact Eventually.of_forall fun _ => ⟨⟨(),a.1⟩,⟨rfl,fun i _ => Empty.elim i⟩,
      rfl,fun i _ => Empty.elim i⟩
  | succ n ih => exact grow_dense _ ih

def splitPaint (a : J.grow.Paint) : J.Paint :=
  let d := left (r := J.X.rel) (s := J.rel) ⟨a.data,a.lower⟩
  ⟨a.tag.1,d.val,d.property⟩

def part (a : J.grow.Paint) : J.Ideals := right (r := J.X.rel) ⟨a.data,a.lower⟩

theorem split_order (a b : J.grow.Paint) : below a b ↔
    below (J.splitPaint a) (J.splitPaint b) ∧ a.tag.2=b.tag.2 ∧ J.part a ≤ J.part b := by
  constructor
  · rintro ⟨e,h⟩
    exact ⟨⟨congrArg Prod.fst e,fun {i} => h (a := Sum.inl i)⟩,congrArg Prod.snd e,
      fun {i} => h (a := Sum.inr i)⟩
  rintro ⟨⟨e,h⟩,f,k⟩
  refine ⟨Prod.ext e f,?_⟩
  rintro (i|i)
  · exact h (a := i)
  exact k (a := i)

theorem split_fits (w) (a : Col (sorts M w c (n+1))) (x : J.grow.Paint) :
    fits (J.grow.code w a) x ↔
    fits (J.code w ⟨a.tag.1,a.data.1⟩) (J.splitPaint x) ∧
    a.tag.2=x.tag.2 ∧ a.data.2 ≤ J.readAt (J.part x) w := by
  classical
  let b := J.code w ⟨a.tag.1,a.data.1⟩
  change fits (J.merge b a.tag.2 (J.record (w := w) a.data.2)) x ↔ _
  simp only [fits,merge,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨⟨congrArg Prod.fst e,fun i hi => h _ (.inl ⟨i,hi,rfl⟩)⟩,congrArg Prod.snd e,?_⟩
    intro t ht
    have k := a.data.2.property.1 t ht
    exact ⟨k.1,k.2,h _ (.inr ⟨_,(Set.Finite.mem_toFinset _).mpr ⟨t,ht,rfl⟩,rfl⟩)⟩
  rintro ⟨⟨e,h⟩,f,k⟩
  refine ⟨Prod.ext e f,?_⟩
  rintro _ (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
  · exact h _ hi
  obtain ⟨t,ht,rfl⟩ := (Set.Finite.mem_toFinset _).mp hi
  exact (k ht).2.2

end
end Dictionary
end Grid
end Covering
