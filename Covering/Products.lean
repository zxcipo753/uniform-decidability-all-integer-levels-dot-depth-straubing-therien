module

public import Covering.Bounded

@[expose] public section
open Set
namespace Covering
namespace Codes
variable {M : Type} [Fintype M] [DecidableEq M] {k : ℕ}

set_option synthInstance.maxSize 4096

instance (L N : Down M k) : Decidable (down L ⊆ down N) :=
  decidable_of_iff (L.val ⊆ N.val) (by
    change _ ↔ ∀ ⦃t⦄, t ∈ lo L.val → t ∈ lo N.val
    rw [all_mem]
    simp only [mem_lo]
    rfl)

instance (L N : Down M k) : Decidable (down L = down N) :=
  decidable_of_iff (L=N) down_inj.eq_iff.symm

instance (L : Down M k) (p : Color M → Prop) [d : ∀ a : Col M, Decidable (p (col a))] :
    Decidable (allColors (down L) p) := by
  let q (U : Set (Color M)) := U.Nonempty ∧ ∀ a ∈ U, p a
  let test (U : Demand M) : Decidable (q (sets col U)) :=
    decidable_of_iff ((sets col U).Nonempty ∧ ∀ a ∈ U, p (col a))
      (and_congr_right fun _ => all_mem.symm)
  letI : ∀ t : Shape M, Decidable (everywhere q (tree t)) := allD _ q test
  exact decidable_of_iff (∀ t ∈ L.val, everywhere q (tree t)) all_mem.symm

def recordBound (M : Type) [Fintype M] [DecidableEq M] (k : ℕ) := Fintype.card (Col M × Down M k)

theorem record_eq : recordBound M k = Nat.card (RecordSpace M k) := by
  let f : Down M k → {L : Lower M // valid k L} := fun l => ⟨down l,l.property⟩
  have hf : Function.Bijective f := by
    refine ⟨fun _ _ h => down_inj (congrArg Subtype.val h),?_⟩
    rintro ⟨L,h⟩
    obtain ⟨l,rfl⟩ := down_onto h
    exact ⟨l,rfl⟩
  unfold recordBound
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.prodCongr (Equiv.ofBijective _ col_bij) (Equiv.ofBijective _ hf))

variable [Monoid M]
set_option synthInstance.maxSize 4096

instance (U V W : Demand M) : Decidable (combine (sets col U) (sets col V) (sets col W)) :=
  decidable_of_iff ((sets col U).Nonempty ∧
    ∀ a ∈ U, ∃ b ∈ V, ∃ c ∈ W, Color.product (col a) (col b) (col c))
    (by simp only [combine,all_mem,ex_mem])

instance (t u v : Shape M) : Decidable (Joined Color.product (tree t) (tree u) (tree v)) := by
  letI := alignD (sets col) combine (fun _ _ _ => inferInstance) t u v
  exact decidable_of_iff _ joined_iff.symm

instance (t : Shape M) (L N : Down M k) :
    Decidable (tree t ∈ timesLower (down L) (down N)) :=
  decidable_of_iff (∃ u ∈ L.val, ∃ v ∈ N.val, Joined Color.product (tree t) (tree u) (tree v))
    (by simp only [timesLower,templateProduct,mem_ofPred_eq,down,lo,ex_mem])

def prodSet (L N : Down M k) :=
  (trees (Demand M) k).filter fun t => tree t ∈ timesLower (down L) (down N)

theorem prod_spec (L N : Down M k) : lo (prodSet L N) = timesLower (down L) (down N) := by
  ext t
  obtain ⟨u,rfl⟩ := tree_equiv.2 t
  rw [mem_lo,prodSet,Finset.mem_filter,tree_mem]
  exact and_iff_right_of_imp fun hu => by
    simpa only [tree,tree_size] using (times_valid L.property).1 _ hu |>.1

def prod (L N : Down M k) : Down M k :=
  ⟨prodSet L N,by rw [prod_spec]; exact times_valid L.property⟩

theorem down_prod (L N : Down M k) : down (prod L N) = timesLower (down L) (down N) :=
  prod_spec L N

end Codes
end Covering
