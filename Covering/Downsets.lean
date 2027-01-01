module

public import Covering.Tower

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {X Y M : Type} {r : X → X → Prop} {s : Y → Y → Prop}

abbrev Lower (r : X → X → Prop) := {S : Set X // lower r S}

theorem lower_sum (h : WellQuasiOrdered (fun a b : Lower r => a ≤ b))
    (k : WellQuasiOrdered (fun a b : Lower s => a ≤ b)) :
    WellQuasiOrdered (fun a b : Lower (separate r s) => a ≤ b) := by
  intro f
  let l (i : ℕ) : Lower r := ⟨Sum.inl ⁻¹' (f i).val,fun {a b} e =>
    (f i).property (x := Sum.inl a) (y := Sum.inl b) e⟩
  let u (i : ℕ) : Lower s := ⟨Sum.inr ⁻¹' (f i).val,fun {a b} e =>
    (f i).property (x := Sum.inr a) (y := Sum.inr b) e⟩
  obtain ⟨i,j,e,a,b⟩ := h.prod k (fun i => (l i,u i))
  refine ⟨i,j,e,?_⟩
  change (f i).val ⊆ (f j).val
  rintro (x|y) d
  · exact show (l j).val x from a (a := x) d
  exact show (u j).val y from b (a := y) d

instance : IsPreorder (Full M X r) below where
  refl _ := ⟨rfl,Subset.rfl⟩
  trans _ _ _ h k := ⟨h.1.trans k.1,h.2.trans k.2⟩

theorem full_wqo [Finite M] (k : WellQuasiOrdered (fun a b : Lower r => a ≤ b)) :
    WellQuasiOrdered (below (M := M) (r := r)) := by
  intro f
  let g (i : ℕ) : Lower r := ⟨(f i).data,(f i).lower⟩
  exact (show WellQuasiOrdered (@Eq M) from Finite.wellQuasiOrdered _).prod k
    (fun i => ((f i).tag,g i))

theorem lower_step [Finite M] [IsPreorder X r] (h : WellQuasiOrdered r)
    (k : WellQuasiOrdered (fun a b : Lower r => a ≤ b)) :
    WellQuasiOrdered (fun a b : Lower (templateLe (M := M) r) => a ≤ b) := by
  intro f
  choose P hp using fun i => presentation h (f i).val (f i).property
  have w := finset_wqo (Weak.tree_wqo (bag_wqo (bag_wqo (full_wqo (M := M) k))))
  obtain ⟨i,j,e,m⟩ := w P
  refine ⟨i,j,e,?_⟩
  change (f i).val ⊆ (f j).val
  rw [hp,hp]
  exact (inclusion _ _).mpr m

theorem lower_wqo (l : List ℕ) :
    WellQuasiOrdered (fun a b : Lower (domain l).rel => a ≤ b) := by
  induction l with
  | nil =>
    intro f
    refine ⟨0,1,by decide,?_⟩
    change (f 0).val ⊆ (f 1).val
    intro x
    exact Empty.elim x
  | cons m l ih => exact lower_sum ih (lower_step (M := Fin m) (domain l).wqo ih)

theorem profiles_wqo (l : List ℕ) (m : ℕ) :
    WellQuasiOrdered (fun a b : Lower (templateLe (M := Fin m) (domain l).rel) => a ≤ b) :=
  lower_step (domain l).wqo (lower_wqo l)

end Presentation
end Covering
