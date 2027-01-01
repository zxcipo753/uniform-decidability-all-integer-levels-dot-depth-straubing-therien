module

public import Covering.GridDense
public import Covering.GridObservation

@[expose] public section
open Set Filter
namespace Covering
namespace Grid
namespace Dictionary
open Presentation
noncomputable section

variable {M : Type} [Monoid M] [Finite M] {c : Sizes} {n : ℕ}

variable (J : Dictionary M c n)

def value (P : J.Written) : Limit M c n := J.assemble ⟨language permits P,language_lower P⟩

def present (d : Limit M c n) : J.Written :=
  (presentation J.X.wqo _ (J.languageAt d).property).choose

theorem present_eq (d : Limit M c n) :
    (J.languageAt d).val = language permits (J.present d) :=
  (presentation J.X.wqo _ (J.languageAt d).property).choose_spec

theorem value_present (d : Limit M c n) : J.value (J.present d) = d :=
  (congrArg J.assemble (Subtype.ext (J.present_eq d).symm)).trans (J.rebuild d)

structure PaintLaw where
  op : Operation J.Paint
  proj : ∀ w, J.Paint → Col (sorts M w c n)
  adj : ∀ w d x, fits (J.code w d) x ↔ d ≤ proj w x
  law : ∀ w, op.Projection (proj w) Grid.times

variable {J} (L : J.PaintLaw)

theorem PaintLaw.tensor_value (P Q : J.Written) :
    J.value (L.op.tensor P Q) = J.value P * J.value Q := by
  apply Subtype.ext
  funext w
  apply Subtype.ext
  change (J.readAt _ w).val = (J.readAt _ w * J.readAt _ w).val
  rw [exact_product,readAt_eq,readAt_eq,readAt_eq]
  exact inverse_product (L.proj w) (J.code w) (L.adj w) P L.op _ (L.law w) Q (w n)

theorem times_mono {S : Sorts} {a b d x y : Col S} (h : Grid.times a b d)
    (p : b ≤ x) (q : d ≤ y) : Grid.times a x y :=
  ⟨h.1.trans p.1,h.2.1.trans q.1,h.2.2.trans (S.mono p.2 q.2)⟩

def startLaw (M : Type) [Monoid M] [Finite M] (c : Sizes) : (all M c 0).PaintLaw where
  op := ⟨fun _ _ => True,fun x y => ⟨@HMul.hMul M M M _ x.tag y.tag,∅,by intro x y _ h; exact h⟩⟩
  proj _ x := ⟨(),x.tag⟩
  adj _ _ _ := ⟨fun h => ⟨rfl,h.1⟩,fun h => ⟨h.2,fun i _ => Empty.elim i⟩⟩
  law _ := ⟨fun _ _ _ => ⟨fun h => ⟨trivial,rfl,h.2.2⟩,fun h => ⟨rfl,rfl,h.2.2⟩⟩,
    times_mono⟩

def combinePaint (J : Dictionary M c n) (x : J.Paint) (g : Fin (c n+1)) (a : J.Ideals) :
    J.grow.Paint :=
  let s := pack (r := J.X.rel) ⟨x.data,x.lower⟩ a
  ⟨(x.tag,g),s.val,s.property⟩

def coord (J : Dictionary M c n) (x : J.grow.Paint) := J.assemble (J.part x)

def PaintLaw.extendOp : Operation J.grow.Paint where
  matchesGrade x y := L.op.matchesGrade (J.splitPaint x) (J.splitPaint y) ∧ x.tag.2=y.tag.2
  times x y := J.combinePaint (L.op.times (J.splitPaint x) (J.splitPaint y))
    x.tag.2 (J.languageAt (J.coord x * J.coord y))

def PaintLaw.extendProj (w) (x : J.grow.Paint) : Col (sorts M w c (n+1)) :=
  let z := L.proj w (J.splitPaint x)
  ⟨(z.tag,x.tag.2),(z.data,(J.coord x).val w)⟩

theorem readback (J : Dictionary M c n) (d : Limit M c n) (w) :
    J.readAt (J.languageAt d) w = d.val w :=
  congrArg (fun t : Limit M c n => t.val w) (J.rebuild d)

def PaintLaw.grow : J.grow.PaintLaw where
  op := L.extendOp
  proj := L.extendProj
  adj := by
    intro w a x
    rw [J.split_fits,L.adj]
    exact ⟨fun ⟨⟨e,k⟩,f,m⟩ => ⟨Prod.ext e f,k,m⟩,fun ⟨h,k,m⟩ =>
      ⟨⟨congrArg Prod.fst h,k⟩,congrArg Prod.snd h,m⟩⟩
  law := by
    intro w
    refine ⟨?_,times_mono⟩
    intro a x y
    have eq := (L.law w).commute ⟨a.tag.1,a.data.1⟩ (J.splitPaint x) (J.splitPaint y)
    have k := J.readback (J.coord x * J.coord y) w
    constructor
    · rintro ⟨h,f,l,m⟩
      obtain ⟨u,e,g⟩ := eq.mp ⟨congrArg Prod.fst h,congrArg Prod.fst f,l⟩
      exact ⟨⟨u,(congrArg Prod.snd h).symm.trans (congrArg Prod.snd f)⟩,
        Prod.ext e (show a.tag.2=x.tag.2 from congrArg Prod.snd h),g,le_trans m (le_of_eq k.symm)⟩
    rintro ⟨⟨u,v⟩,h,l,m⟩
    obtain ⟨e,f,g⟩ := eq.mpr ⟨u,congrArg Prod.fst h,l⟩
    exact ⟨Prod.ext e (show a.tag.2=x.tag.2 from congrArg Prod.snd h),Prod.ext f ((congrArg Prod.snd h).trans v),
      g,le_trans m (le_of_eq k)⟩

def model (M : Type) [Monoid M] [Finite M] (c : Sizes) : (n : ℕ) → (all M c n).PaintLaw
  | 0 => startLaw M c
  | n+1 => (model M c n).grow

end
end Dictionary
end Grid
end Covering
