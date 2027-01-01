module

public import Covering.Products

@[expose] public section
open Set
namespace Covering
namespace Codes
set_option synthInstance.maxSize 4096
variable {M X : Type} [Fintype M] [DecidableEq M] {k : ℕ}

class InspectFrame (G : Frame X (Color M)) where
  edge : ∀ i j, Decidable (G.rel i j)
  permission : ∀ i (a : Col M), Decidable (G.allows i (col a))

variable (G : Frame X (Color M)) [InspectFrame G]
instance (i j : X) : Decidable (G.rel i j) := InspectFrame.edge i j
instance (i : X) (a : Col M) : Decidable (G.allows i (col a)) := InspectFrame.permission i a

instance (i : X) (U : Demand M) : Decidable (∀ a ∈ sets col U, G.allows i a) :=
  decidable_of_iff (∀ a ∈ U, G.allows i (col a)) all_mem.symm

instance (a : Col M) (s : M) (S : Finset M) :
    Decidable (col a = Color.top s (S : Set M)) :=
  decidable_of_iff (a.1=s ∧ fam a.2.1 = Families.down (S : Set M) ∧ a.2.2.val=height M)
    (by simp only [col,Color.top,Color.mk.injEq,Fin.ext_iff,height_eq])

instance (i : X) (s : M) (S : Finset M) :
    Decidable (G.allows i (Color.top s (S : Set M))) :=
  decidable_of_iff (∃ a : Col M, col a = Color.top s (S : Set M) ∧ G.allows i (col a)) (by
    obtain ⟨a,ha⟩ := col_bij.2 (Color.top s (S : Set M))
    rw [← ha]
    simp [col_bij.1.eq_iff])

variable [Fintype X]

def mapsD : ∀ s (t : Shape M), Decidable (maps G s (tree t))
  | s, .node U l => by
    rw [tree,liftTree,maps]
    letI : ∀ p, Decidable (∀ t ∈ l.map (liftTree (sets col)), maps G p t) :=
      fun p => inListD _ l (maps G p) (fun t _ => mapsD p t)
    infer_instance
termination_by _ t => sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption : _ ∈ l)
  simp only [Tree.node.sizeOf_spec]
  omega

instance (s : X) (t : Shape M) : Decidable (maps G s (tree t)) := mapsD G s t

instance (s : X) (L : Down M k) : Decidable (∀ t ∈ down L, maps G s t) :=
  decidable_of_iff (∀ t ∈ L.val, maps G s (tree t)) all_mem.symm

instance (L : Down M k) : Decidable (∀ t ∈ down L, ∃ s, maps G s t) :=
  decidable_of_iff (∀ t ∈ L.val, ∃ s, maps G s (tree t)) (all_mem (p := fun u => ∃ s, maps G s u)).symm

instance (a : Col M) (L : Down M k) (Z : Fam M) :
    Decidable (joint G (col a) (down L) (fam Z)) :=
  decidable_of_iff (∀ S : Finset M, (S : Set M) ∈ (fam Z).val → ∀ s ∈ S, ∃ v p,
    G.rel v p ∧ G.allows v (Color.top s (S : Set M)) ∧ G.allows p (col a) ∧
    ∀ t ∈ down L, maps G p t) (by
      unfold joint
      rw [(coe_onto (M := M)).forall]
      rfl)

end Codes
end Covering
