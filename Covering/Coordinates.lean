module

public import Covering.Windows

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {X Y M D : Type} {r : X → X → Prop} {s : Y → Y → Prop}

def left (x : Lower (separate r s)) : Lower r :=
  ⟨Sum.inl ⁻¹' x.val,fun {a b} k => x.property (x := Sum.inl a) (y := Sum.inl b) k⟩

def right (x : Lower (separate r s)) : Lower s :=
  ⟨Sum.inr ⁻¹' x.val,fun {a b} k => x.property (x := Sum.inr a) (y := Sum.inr b) k⟩

def pack (a : Lower r) (b : Lower s) : Lower (separate r s) :=
  ⟨{x | Sum.elim a.val b.val x},by
    rintro (x|x) (y|y) h
    · exact a.property h
    · cases h
    · cases h
    exact b.property h⟩

def joinedMul (m : Lower r → Lower r → Lower r) (p : Lower s → Lower s → Lower s)
    (a b : Lower (separate r s)) :=
  pack (m (left a) (left b)) (p (right a) (right b))

noncomputable def View.joined {m : Lower r → Lower r → Lower r} {p : Lower s → Lower s → Lower s}
    (v : View r m) (w : View s p) : View (separate r s) (joinedMul m p) := by
  classical
  exact {
    carrier := v.carrier × w.carrier
    ord := inferInstance
    fin := inferInstance
    restrictTo := fun a => (v.restrictTo (left a),w.restrictTo (right a))
    onto := by
      rintro ⟨x,y⟩
      obtain ⟨a,rfl⟩ := v.onto x
      obtain ⟨b,rfl⟩ := w.onto y
      exact ⟨pack a b,rfl⟩
    liftList := fun a => (v.liftList a.1).image Sum.inl ∪ (w.liftList a.2).image Sum.inr
    times := fun a b => (v.times a.1 b.1,w.times a.2 b.2)
    adj := by
      intro d a
      change _ ↔ d.1 ≤ v.restrictTo (left a) ∧ d.2 ≤ w.restrictTo (right a)
      rw [← v.adj,← w.adj]
      simp only [Finset.mem_union,Finset.mem_image]
      constructor
      · intro h
        exact ⟨fun i k => h _ (.inl ⟨i,k,rfl⟩),fun i k => h _ (.inr ⟨i,k,rfl⟩)⟩
      rintro ⟨h,k⟩ _ (⟨i,l,rfl⟩|⟨i,l,rfl⟩)
      · exact h i l
      exact k i l
    mono := fun h k => ⟨v.mono h.1 k.1,w.mono h.2 k.2⟩
    comm := fun a b => Prod.ext (v.comm (left a) (left b)) (w.comm (right a) (right b))
  }

structure Tower where
  dom : Domain
  mul : Lower dom.rel → Lower dom.rel → Lower dom.rel
  views : (ℕ → ℕ) → View dom.rel mul

namespace Tower

def empty : Tower where
  dom := ⟨Empty,Eq,inferInstance,Finite.wellQuasiOrdered _⟩
  mul a _ := a
  views _ := {
    carrier := Unit
    ord := inferInstance
    fin := inferInstance
    restrictTo := fun _ => ()
    onto := fun _ => ⟨⟨∅,by simp [lower]⟩,rfl⟩
    liftList := fun _ => ∅
    times := fun _ _ => ()
    adj := by intro d a; cases d; simp
    mono := fun _ _ => le_rfl
    comm := fun _ _ => rfl
  }

variable (T : Tower) [Finite M] (g : Tags M)

abbrev Layer (T : Tower) (M : Type) :=
  Lower (templateLe (M := M) T.dom.rel)

noncomputable def present (x : T.Layer M) :=
  (presentation T.dom.wqo _ x.property).choose

theorem presents (x : T.Layer M) : x.val=language permits (T.present x) :=
  (presentation T.dom.wqo _ x.property).choose_spec

noncomputable def product (a b : T.Layer M) : T.Layer M :=
  let P := (fullOp g T.mul).tensor (T.present a) (T.present b)
  ⟨language permits P,language_lower P⟩

variable (w : ℕ → ℕ) (K : ℕ)

theorem tensor_all (P Q : Forest M T.dom.sort T.dom.rel) :
    restrict (T.views w).raw K (language permits ((fullOp g T.mul).tensor P Q)) =
      templateProduct ((T.views w).prod g)
        (restrict (T.views w).raw K (language permits P))
        (restrict (T.views w).raw K (language permits Q)) :=
  inverse_product (T.views w).project (T.views w).raw (T.views w).raw_adj P
    (fullOp g T.mul) _ ((T.views w).projection g) Q K

theorem coordinates (a b : T.Layer M) :
    restrict (T.views w).raw K (T.product g a b).val =
      templateProduct ((T.views w).prod g)
        (restrict (T.views w).raw K a.val) (restrict (T.views w).raw K b.val) := by
  have eq := T.tensor_all g w K (T.present a) (T.present b)
  rw [← T.presents a,← T.presents b] at eq
  exact eq

variable [Nonempty M]

abbrev Grid (T : Tower) (M : Type) [Finite M] (w : ℕ → ℕ) (K : ℕ) :=
  Window ((T.views w).raw (M := M)) K T.dom.rel

noncomputable def gridMul (a b : T.Grid M w K) : T.Grid M w K := by
  refine ⟨templateProduct ((T.views w).prod g) a.val b.val,?_⟩
  obtain ⟨x,hx⟩ := a.property
  obtain ⟨y,hy⟩ := b.property
  refine ⟨T.product g x y,?_⟩
  rw [← hx,← hy]
  exact T.coordinates g w K x y

noncomputable def layerView : View (templateLe (M := M) T.dom.rel) (T.product g) where
  carrier := T.Grid M w K
  ord := inferInstance
  fin := finite_window _ _
  restrictTo := window _ _
  onto := fun a => by obtain ⟨x,e⟩ := a.property; exact ⟨x,Subtype.ext e⟩
  liftList := record _ _
  times := T.gridMul g w K
  adj := window_adj _ _
  mono := by
    rintro a b c d h k t ⟨u,hu,v,hv,m⟩
    exact ⟨u,h hu,v,k hv,m⟩
  comm := fun a b => Subtype.ext (T.coordinates g w K a b)

noncomputable def push : Tower where
  dom := ⟨T.dom.sort ⊕ TemplateAt M T.dom.sort,separate T.dom.rel (templateLe T.dom.rel),
    inferInstance,sum_wqo T.dom.wqo (template_wqo T.dom.wqo)⟩
  mul := joinedMul T.mul (T.product g)
  views h := let z := fun k => h (k+1)
             (T.views z).joined (T.layerView g z (h 0))

/-- The tag consists of a monoid label and all grades strictly above the current index. -/
def tags (B G : Type) [Mul B] : Tags (B × G) where
  same x y := x.2=y.2
  times x y := (x.1*y.1,x.2)

def vectors : List ℕ → ℕ
  | [] => 0
  | n::l => n+(n+1)*vectors l

theorem count_vectors (n : ℕ) (l) : vectors (n::l)+1=(n+1)*(vectors l+1) := by
  rw [vectors,Nat.mul_add,Nat.mul_one]; omega

noncomputable def build (B : Type) [Monoid B] [Finite B] : List ℕ → Tower
  | [] => empty
  | _::l => (build B l).push (tags B (Fin (vectors l+1)))

theorem all_widths (B : Type) [Monoid B] [Finite B] (higher : List ℕ)
    (P Q : Forest (B × Fin (vectors higher+1)) (build B higher).dom.sort (build B higher).dom.rel) :
    ∀ (widths : ℕ → ℕ) (size : ℕ),
    let S := build B higher
    let v := S.views widths
    let tag := tags B (Fin (vectors higher+1))
    restrict v.raw size (language permits ((fullOp tag S.mul).tensor P Q)) =
      templateProduct (v.prod tag) (restrict v.raw size (language permits P))
        (restrict v.raw size (language permits Q)) :=
  fun _ _ => tensor_all _ _ _ _ P Q

end Tower
end Presentation
end Covering
