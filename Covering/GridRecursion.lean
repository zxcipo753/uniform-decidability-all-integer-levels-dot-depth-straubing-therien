module

public import Covering.GridPalette

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
noncomputable section

variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}
open Projected
variable {J : Dictionary M c n} {L : J.PaintLaw}
namespace Palette
variable (R : Palette L) (K : ℕ)

def start (M : Type) [Monoid M] [Finite M] (c : Sizes) : Palette (startLaw M c) where
  dense := codes_full M c 0
  Z := Col (top M)
  ord := inferInstance
  fin := inferInstance
  proj := (startLaw M c).proj 0
  mono := fun _ _ h => ⟨rfl,h.1⟩
  onto := fun a => ⟨⟨a.data,∅,by intro x y _ h; exact h⟩,by cases a; rfl⟩
  prod := Grid.times
  law := (startLaw M c).law 0
  bound := Nat.card M
  size := Nat.card_le_card_of_injective (fun a : Col (top M) => (a.data : M))
    (by rintro ⟨_,_⟩ ⟨_,_⟩ h; exact congrArg₂ Slice.mk rfl h)
  kept _ := True
  reflect := fun _ _ _ h => ⟨h.2,fun {i} => Empty.elim i⟩

abbrev Extended := Slice (Fin (c n+1)) (R.Z × R.Table K)

def addColor (x : J.grow.Paint) : R.Extended K :=
  ⟨x.tag.2,R.proj (J.splitPaint x),R.see K (J.coord x)⟩

def nextProd (a b d : R.Extended K) := a.tag=b.tag ∧ a.tag=d.tag ∧
  R.prod a.data.1 b.data.1 d.data.1 ∧ a.data.2 ≤ b.data.2*d.data.2

theorem add_onto : Function.Surjective (R.addColor K) := by
  rintro ⟨g,z,a⟩
  obtain ⟨x,rfl⟩ := R.onto z
  obtain ⟨y,rfl⟩ := R.see_onto K a
  refine ⟨J.combinePaint x g (J.languageAt y),?_⟩
  change Slice.mk g (R.proj x,R.see K (J.assemble (J.languageAt y))) = _
  rw [J.rebuild]

theorem add_law : L.grow.op.Projection (R.addColor K) (R.nextProd K) := by
  constructor
  · intro a x y
    have e := R.law.commute a.data.1 (J.splitPaint x) (J.splitPaint y)
    have h : (R.addColor K (L.grow.op.times x y)).data.2 =
        R.see K (J.coord x) * R.see K (J.coord y) := by
      change R.see K (J.assemble (J.languageAt (J.coord x * J.coord y))) = _
      rw [J.rebuild,see_mul]
    constructor
    · rintro ⟨u,v,p,q⟩
      obtain ⟨l,m⟩ := e.mp p
      exact ⟨⟨l,u.symm.trans v⟩,u,m,q.trans_eq h.symm⟩
    rintro ⟨⟨l,k⟩,u,m,q⟩
    exact ⟨u,u.trans k,e.mpr ⟨l,m⟩,q.trans_eq h⟩
  rintro a b d x y ⟨u,v,p,q⟩ ⟨e,f,g⟩ ⟨l,m,i⟩
  exact ⟨u.trans e,v.trans l,R.law.mono p f m,q.trans (R.compatible K g i)⟩

theorem add_size : Nat.card (R.Extended K) ≤ (c n+1)*(R.bound * 2^count R.bound K) := by
  have le := Nat.card_le_card_of_injective (fun x : R.Extended K => (x.tag,x.data))
    (by rintro ⟨_,_⟩ ⟨_,_⟩ h; simpa using h)
  rw [Nat.card_prod,Nat.card_prod,Nat.card_fin] at le
  exact le.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul R.size (R.table_size K)))

def step : Palette L.grow where
  dense := J.grow_dense R.dense
  Z := R.Extended K
  ord := inferInstance
  fin := inferInstance
  proj := R.addColor K
  mono := by
    intro a b h
    obtain ⟨l,e,m⟩ := (J.split_order a b).mp h
    exact ⟨e,R.mono _ _ l,R.see_mono K (J.assemble_mono m)⟩
  onto := R.add_onto K
  prod := R.nextProd K
  law := R.add_law K
  bound := (c n+1)*(R.bound * 2^count R.bound K)
  size := R.add_size K
  kept x := R.kept (J.splitPaint x) ∧ R.goal K (J.coord x)
  reflect := by
    rintro a ⟨h,g⟩ b ⟨e,p,q⟩
    have v := R.reflects K (b := J.coord b) g q
    have z := (J.iso_order _ _).mpr v
    unfold coord at z
    rw [J.recover R.dense,J.recover R.dense] at z
    exact (J.split_order _ _).mpr ⟨R.reflect _ h _ p,e,z⟩

def build (M : Type) [Monoid M] [Finite M] (c : Sizes) (K : ℕ) :
    (n : ℕ) → Palette (model M c n)
  | 0 => start M c
  | n+1 => (build M c K n).step K

end Palette
end
end Dictionary
end Grid
end Covering
