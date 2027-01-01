module

public import Covering.Engine

@[expose] public section
open Set
namespace Covering
namespace Free
variable {A B Q I : Type}

theorem pol_Union {C : LanguageFamily A} [Finite I] (F : I → Set (List A))
    (h : ∀ i, Polynomial C (F i)) : Polynomial C (⋃ i, F i) := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ s : Finset I, Polynomial C (⋃ i ∈ s, F i) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (Polynomial.empty (B := C))
  | insert i s _ ih => rw [Finset.set_biUnion_insert]; exact .union (h i) ih

theorem poly_lift {C D : LanguageFamily A} (h : C ⊆ D) {U}
    (p : Polynomial C U) : Polynomial D U := by
  induction p with
  | empty => exact .empty
  | base e => exact .base (h e)
  | union _ _ a b => exact .union a b
  | mark i _ _ a b => exact .mark i a b

theorem dd_inc (k : ℕ) : dotDepth A 0 ⊆ dotDepth A k := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact fun _ h => Algebra.base (Polynomial.base (ih h))

structure Reader (A B Q : Type) where
  step : Q → A → Q
  emit : Q → A → Option B

namespace Reader

variable (R : Reader A B Q)

def run (q : Q) (w : List A) := w.foldl R.step q
def out (q : Q) : List A → List B
  | [] => []
  | a::w => (R.emit q a).toList ++ out (R.step q a) w

theorem run_app (q : Q) (u v) : R.run q (u++v) = R.run (R.run q u) v := List.foldl_append

theorem out_app (q : Q) (u v) : R.out q (u++v)= R.out q u ++ R.out (R.run q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    change R.out q (a::(u++v)) = _ ++ R.out (R.run (R.step q a) u) v
    rw [out,out,ih,List.append_assoc]

theorem locate (q : Q) {w u b v} (h : R.out q w = u++b::v) :
    ∃ l a r, w=l++a::r ∧ R.out q l=u ∧ R.emit (R.run q l) a=some b ∧
      R.out (R.step (R.run q l) a) r=v := by
  induction w generalizing q u with
  | nil => simp [out] at h
  | cons a w ih =>
    rw [out] at h
    cases he : R.emit q a with
    | none =>
      rw [he] at h
      obtain ⟨l,i,r,rfl,e,f,g⟩ := ih _ h
      exact ⟨a::l,i,r,rfl,by rw [out,he]; exact e,f,g⟩
    | some c =>
      rw [he] at h
      cases u with
      | nil =>
        obtain ⟨rfl,e⟩ := List.cons.inj h
        exact ⟨[],a,w,rfl,rfl,he,e⟩
      | cons d u =>
        obtain ⟨rfl,e⟩ := List.cons.inj h
        obtain ⟨l,i,r,rfl,k,f,g⟩ := ih _ e
        exact ⟨a::l,i,r,rfl,by rw [out,he,k]; rfl,f,g⟩

def pull (q r : Q) (U : Set (List B)) := {w | R.run q w=r ∧ R.out q w ∈ U}
def endsAt (q r : Q) := {w | R.run q w=r}

variable [Finite A] [Finite Q]

theorem pull_mark {U V} {C : LanguageFamily A}
    (hu : ∀ q r, Polynomial C (R.pull q r U))
    (hv : ∀ q r, Polynomial C (R.pull q r V)) (b : B) (q r : Q) :
    Polynomial C (R.pull q r (marked U b V)) := by
  let I := {p : Q × A // R.emit p.1 p.2 = some b}
  let F (i : I) := marked (R.pull q i.val.1 U) i.val.2
    (R.pull (R.step i.val.1 i.val.2) r V)
  have e : R.pull q r (marked U b V) = ⋃ i, F i := by
    ext w
    constructor
    · rintro ⟨h,u,v,e,hu',hv'⟩
      obtain ⟨l,i,s,rfl,el,ei,es⟩ := R.locate q e
      rw [run_app] at h
      exact mem_iUnion.mpr ⟨⟨(R.run q l,i),ei⟩,l,s,rfl,⟨rfl,el.symm ▸ hu'⟩,h,es.symm ▸ hv'⟩
    intro h
    obtain ⟨⟨⟨p,a⟩,i⟩,l,s,rfl,⟨hl,hl'⟩,hs,hs'⟩ := mem_iUnion.mp h
    change R.emit p a=some b at i
    change R.run q l=p at hl
    refine ⟨by rw [run_app,hl]; exact hs,R.out q l,R.out (R.step p a) s,?_,hl',hs'⟩
    rw [out_app,hl,out,i]
    rfl
  rw [e]
  exact pol_Union _ fun _ => .mark _ (hu _ _) (hv _ _)

def Local := ∀ q r, Polynomial (dotDepth A 0) (R.endsAt q r)

theorem translate (locality : R.Local) (k : ℕ) (hk : 0 < k) {U} (h : U ∈ straubing B k) (q r : Q) :
    R.pull q r U ∈ dotDepth A k := by
  suffices ∀ n, ∀ V ∈ straubing B n, ∀ i j, Polynomial (dotDepth A n) (R.pull i j V) ∧
      (0 < n → R.pull i j V ∈ dotDepth A n) by
    exact (this k U h q r).2 hk
  intro n
  induction n with
  | zero =>
    simp only [straubing_zero]
    rintro _ (rfl|rfl) i j
    · simp only [pull,mem_empty_iff_false,and_false,ofPred_false]
      exact ⟨.empty,by omega⟩
    simpa [pull,endsAt] using locality i j
  | succ n ih =>
    have poly (W) (hw : Polynomial (straubing B n) W) :
        ∀ i j, Polynomial (dotDepth A n) (R.pull i j W) := by
      induction hw with
      | empty => intro i j; simp [pull]; exact .empty
      | base e => exact fun i j => (ih _ e i j).1
      | @union U V _ _ a b =>
        intro i j
        rw [show R.pull i j (U ∪ V) = R.pull i j U ∪ R.pull i j V by ext; simp [pull]; tauto]
        exact .union (a i j) (b i j)
      | mark b _ _ a c => exact R.pull_mark a c b
    intro V hv i j
    suffices R.pull i j V ∈ dotDepth A (n+1) from ⟨.base this,fun _ => this⟩
    change Algebra {W | Polynomial (straubing B n) W} V at hv
    have ep : R.pull i j univ ∈ dotDepth A (n+1) := by
      rw [show R.pull i j univ = R.endsAt i j by ext; simp [pull,endsAt]]
      exact Algebra.base (poly_lift (dd_inc n) (locality i j))
    induction hv with
    | top => exact ep
    | base h => exact Algebra.base (poly _ h i j)
    | @inter U V _ _ a b =>
      rw [show R.pull i j (U ∩ V) = R.pull i j U ∩ R.pull i j V by ext; simp [pull]; tauto]
      exact Algebra.inter a b
    | @compl U _ a =>
      rw [show R.pull i j Uᶜ = R.pull i j univ ∩ (R.pull i j U)ᶜ by ext; simp [pull]; tauto]
      exact Algebra.inter ep (Algebra.compl a)

end Reader
end Free
end Covering
