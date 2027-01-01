module

public import Covering.GridObstacle

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Free.Alt

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (j : ℕ)

def sharpAt (G m : ℕ) (f : ℕ → Word A) : Prop :=
  let p := f 0
  p*p=p ∧
  (∃ w c : Sizes, w 0=1 ∧ c 0=G ∧ w 1=m+1 ∧
      (∀ i < 2+j, 0 < w i) ∧ sufficient M w c (2+j)) ∧
  (∃ w c : Sizes, w 0=1 ∧ c 0=G ∧ w 1=m+2 ∧
      (∀ i < 2+j, 0 < w i) ∧ sufficient M w c (2+j)) ∧
  ∀ w c : Sizes, w 0=1 → c 0=G → sufficient M w c (2+j) →
    let a := gradeZero I w c p
    let r := oldAt I b w c j p
    (eval I b w c 1 (j+1)).holds p a ∧ a.data*a.data=a.data ∧ a.tag.2.val < c 0 ∧
    (eval I b w c (2+j) 0).holds p r ∧ r.data*r.data=r.data ∧
    branch I b w c 0 (j+1) p (middleInput I f) ∧
    (w 1=m+1 → serves w c (2+j) r (pad c (oldInput I c f m) j) ∧
      ∀ v, (positive b A j).compare.rel p v → ∀ g s, joinTest I c j f m g s →
        ¬supported I b w c (2+j) 0 v s) ∧
    (m+2 ≤ w 1 → joinTest I c j f m (c 0) (pad c (newInput I c f m) j) ∧
      supported I b w c (2+j) 0 p (pad c (newInput I c f m) j))

variable {Q : Type} [Fintype Q] (E : DFA A Q)

theorem exact_width (G m : ℕ) (ok : Nat.card (D (top (Automata.generated
    (Q := fun _ : Option Empty => Q) (family E))) 1) ≤ G)
    (f : ℕ → Word A) (h : Chain E j (m+1) f) (e : f 0*f 0=f 0)
    (z : rigid E b j (f 0)) :
    sharpAt (masked E) b j G m f := by
  let M' := Automata.generated (Q := fun _ : Option Empty => Q) (family E)
  have pos : 0 < G := by
    have : Nonempty (D (top M') 1) := ⟨1⟩
    exact lt_of_lt_of_le Nat.card_pos ok
  refine ⟨e,complete_grid M' G ok m j,complete_grid M' G ok (m+1) j,?_⟩
  intro w c s g big
  have truth := grade_zero_true (masked E) b w c (f 0) (j+1)
  refine ⟨truth,grade_zero_idem (masked E) w c _ e,show 0 < c 0 by omega,
    old_true _ _ 0 _ _ _ big _ _ truth,old_idem _ _ _ _ _ _ e,
    middle_serves _ _ _ _ _ _ s,?_,?_⟩
  · intro size
    exact ⟨old_serves _ _ _ _ _ _ _ big size.ge (h.1 b),
      no_join _ _ _ _ _ big f m size (clash b j E f _ h z)⟩
  intro wide
  exact ⟨pad_moved c (joinedRoot (M := M') 1 ((c 0,middleInput (masked E) f) : Req M' 1))
    (oldInput (masked E) c f m) (newInput (masked E) c f m) rfl j,new_serves _ _ _ _ _ _ _ big wide (h.1 b)⟩

theorem finite_positive
    (h : accepts E ∈ (positive b A j).sets) :
    Free.Polynomial (hierarchy b A j) {w | w ∈ E.accepts} := by
  rw [← test_trace]
  change {w | w ∈ E.accepts} ∈ {U | Free.Polynomial (traces (booleanLevel b A j)) U}
  rw [← traces_pol]
  refine ⟨accepts E,h,?_⟩
  ext w
  change run E (word w) E.start ∈ E.accept ↔ E.evalFrom E.start w ∈ E.accept
  rw [finite_run]

/-- Theorem C.1. Here j+1 is the paper's Boolean level and m+1 the
number of old nonroot vertices on the alternating branch. -/
theorem sharp_obstruction (j : ℕ) (large : 0 < j) :
    Nat.card (Letters j)=j+1+4 ∧
    ∃ (Q : Type) (_ : Fintype Q) (E : DFA (Letters j) Q), Nat.card Q=2*(j+1)+2 ∧
      (∀ b, Free.Polynomial (hierarchy b (Letters j) (j+1)) {w | w ∈ E.accepts} ∧
        {w | w ∈ E.accepts} ∉ hierarchy b (Letters j) (j+1)) ∧
      ∀ m, ∃ f, Chain E j (m+1) f ∧ ∀ b G, Nat.card (D (top (Automata.generated
        (Q := fun _ : Option Empty => Q) (family E))) 1) ≤ G →
          sharpAt (masked E) b j G m f := by
  obtain ⟨a,Q,fin,E,count,h,up,low⟩ := sharp_language j large
  refine ⟨a,Q,fin,E,count,fun b => ⟨finite_positive b _ E (up b),low b⟩,?_⟩
  intro m
  obtain ⟨f,k,e,z⟩ := h (m+1)
  exact ⟨f,k,fun b G ok => exact_width b j E G m ok f k e (z b)⟩

end Grid
end Covering
