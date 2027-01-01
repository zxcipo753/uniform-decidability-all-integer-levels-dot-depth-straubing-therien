module

public import Covering.Tensor

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {M X D : Type} {r : X → X → Prop} [Preorder D]
    (π : Full M X r → D) (γ : D → Raw M X)
    (adj : ∀ d c, fits (γ d) c ↔ d ≤ π c)

noncomputable def rawMark (γ : D → Raw M X) (s : Set D) [Finite D] (h : s.Nonempty) :
    Bag (Raw M X) := by
  classical
  refine ⟨(toFinite (γ '' s)).toFinset,?_⟩
  obtain ⟨i,hi⟩ := h
  exact ⟨γ i,(toFinite _).mem_toFinset.mpr ⟨i,hi,rfl⟩⟩

/-- Ungraded empty markings are excluded from the raw language. -/
inductive Read (γ : D → Raw M X) [Finite D] :
    Template D → Tree (Bag (Raw M X)) → Prop
  | node {s : Set D} (h : s.Nonempty) (l : List (Template D × Tree (Bag (Raw M X))))
      (kids : ∀ i ∈ l, Read γ i.1 i.2) :
    Read γ (.node s (l.map Prod.fst)) (.node (rawMark γ s h) (l.map Prod.snd))

variable [Finite D]

include adj in
theorem mark_iff (s : Set D) (h : s.Nonempty) (b : Label M X r) :
    demand π s b ↔ permits (rawMark γ s h) b := by
  classical
  constructor
  · rintro ⟨_,a,ha,k⟩
    refine ⟨a,ha,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := (toFinite (γ '' s)).mem_toFinset.mp hx
    obtain ⟨j,hj,m⟩ := k i hi
    exact ⟨j,hj,(adj i j).mpr m⟩
  rintro ⟨a,ha,k⟩
  refine ⟨h,a,ha,?_⟩
  intro i hi
  obtain ⟨j,hj,m⟩ := k (γ i) ((toFinite (γ '' s)).mem_toFinset.mpr ⟨i,hi,rfl⟩)
  exact ⟨j,hj,(adj i j).mp m⟩

variable (P : Forest M X r)

include adj in
theorem project_tree (t : Template D) (z : ↥(positions P)) :
    (posFrame P (demand π)).above z t ↔
      ∃ u, Read γ t u ∧ (posFrame P permits).above z u := by
  classical
  constructor
  · revert z
    apply Tree.pieces_induction (P := fun v => ∀ z, (posFrame P (demand π)).above z v →
      ∃ u, Read γ v u ∧ (posFrame P permits).above z u) t
    intro s l _ ih x h
    rw [Frame.above] at h
    obtain ⟨y,hy,ha,k⟩ := h
    change demand π s y.val.root at ha
    choose f hf using fun i : {i // i ∈ l} => ih _ i.property y (k _ i.property)
    let w := l.attach.map fun i => (i.val,f i)
    have e : w.map Prod.fst = l := by simp [w,Function.comp_def]
    have all (i) (hi : i ∈ w) : Read γ i.1 i.2 ∧ (posFrame P permits).above y i.2 := by
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
      exact hf j
    have m := Read.node (γ := γ) ha.1 w (fun i hi => (all i hi).1)
    rw [e] at m
    refine ⟨_,m,?_⟩
    rw [Frame.above]
    refine ⟨y,hy,(mark_iff π γ adj _ ha.1 _).mp ha,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact (all i hi).2
  rintro ⟨u,rd,hu⟩
  induction rd generalizing z with
  | node hn l _ ih =>
    rw [Frame.above] at hu ⊢
    obtain ⟨y,hy,hb,k⟩ := hu
    refine ⟨y,hy,(mark_iff π γ adj _ hn _).mpr hb,?_⟩
    intro v hv
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
    exact ih i hi y (k _ (List.mem_map.mpr ⟨i,hi,rfl⟩))

def restrict (γ : D → Raw M X) (K : ℕ) (S : Set (TemplateAt M X)) :=
  {t : Template D | vertices t ≤ K ∧ ∃ u ∈ S, Read γ t u}

include adj in
theorem restriction (K : ℕ) :
    restrict γ K (language permits P) = Operation.coordinate π K P := by
  ext t
  refine and_congr_right fun _ => ?_
  rw [← pos_accepts]
  constructor
  · rintro ⟨u,hu,hr⟩
    obtain ⟨z,hz⟩ := (pos_accepts P _ u).mpr hu
    exact ⟨z,(project_tree π γ adj P t z).mpr ⟨u,hr,hz⟩⟩
  rintro ⟨z,hz⟩
  obtain ⟨u,hr,hu⟩ := (project_tree π γ adj P t z).mp hz
  exact ⟨u,(pos_accepts P _ u).mp ⟨z,hu⟩,hr⟩

include adj in
theorem inverse_product (op : Operation (Full M X r)) (prod : D → D → D → Prop)
    (law : op.Projection π prod) (Q : Forest M X r) (K : ℕ) :
    restrict γ K (language permits (op.tensor P Q)) =
      templateProduct prod (restrict γ K (language permits P)) (restrict γ K (language permits Q)) := by
  rw [restriction π γ adj,restriction π γ adj,restriction π γ adj]
  exact op.product_coordinate P Q π prod law K

end Presentation
end Covering
