module

public import Covering.GridLimit

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Observation

variable {A M : Type} [Monoid M] [Finite M] [Finite A]
variable (I : Input A M) (b : Basis) (c : Sizes) (n j : ℕ)

local instance coordinateTopology (S : Sorts) (K : ℕ) : TopologicalSpace (D S K) := ⊥
local instance discreteCoordinate (S : Sorts) (K : ℕ) : DiscreteTopology (D S K) := ⟨rfl⟩

theorem limit_closed (d : Limit M c n) :
    IsClosed {a : Limit M c n | d ≤ a} := by
  refine closed_all fun w => ?_
  have ev : Continuous (fun a : Limit M c n => a.val w) :=
    (continuous_apply w).comp continuous_subtype_val
  exact (isClosed_discrete {y | d.val w ≤ y}).preimage ev

/-- The context quotient of the complete grid monoid. The topology on the
domain is induced from the product of discrete finite width coordinates. -/
theorem context_quotient (goals : Set (Limit M c n)) (fin : goals.Finite) :
    Finite (Carrier goals) ∧ Function.Surjective (hom goals) ∧
    Monotone (hom goals) ∧
    (∀ a d, d ∈ goals → hom goals d ≤ hom goals a → d ≤ a) ∧
    ∀ q : Carrier goals, IsClosed {s | q ≤ hom goals s} ∧
      IsClosed {x | q ≤ hom goals (complete I b c n j x)} := by
  have h := limit_wqo M c n
  refine ⟨finite_goals limit_mono h fin,onto,Observation.monotone limit_mono _,
    fun _ _ hd e => Observation.reflects hd e,fun q => ⟨?_,?_⟩⟩
  · exact closed_upper limit_mono h id (limit_closed c n) q
  exact closed_upper limit_mono h _ (complete_closed I b c n j) q

end Grid
end Covering
