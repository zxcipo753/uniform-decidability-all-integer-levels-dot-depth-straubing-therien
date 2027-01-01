module

public import Covering.Transport

@[expose] public section
open Set
namespace Covering
variable {A W M : Type} [Monoid W] [TopologicalSpace W] [Monoid M]
    [T2Space W] [CompactSpace W] [FirstCountableTopology W] [ContinuousMul W]
    [Finite A] [Finite M]

omit [CompactSpace W] [FirstCountableTopology W] [ContinuousMul W] in
theorem atoms_closed (D : Words A W) : IsClosed {x | atom D x} := by
  apply Set.Finite.isClosed
  refine ((finite_lists (univ : Set A) finite_univ 1).image D.word).subset ?_
  rintro x ⟨l,rfl,hl⟩
  exact ⟨l,⟨hl,fun _ _ => mem_univ _⟩,rfl⟩

namespace Setting
variable (S : Setting A W M)

omit [FirstCountableTopology W] in
theorem sources_closed (k : ℕ) (E : Families M) : IsClosed {x | S.sources k x E} := by
  cases k with
  | zero =>
    exact (atoms_closed S.D).inter (upper_closed S.hi S.μ S.fibers E)
  | succ k =>
    have hs (i) : IsClosed {x | S.atLevel k x i} := (grade_table _ _ k).closed _
    have hq (i : Families M) : IsClosed {x | E ≤ i*S.Qval x*i} := by
      have eq : {x | E ≤ i*S.Qval x*i} =
          {x | ∃ j, j ≤ S.Qval x ∧ E ≤ i*j*i} := by
        ext x
        constructor
        · exact fun h => ⟨_,le_rfl,h⟩
        rintro ⟨j,hj,h⟩
        exact h.trans (Families.mul_mono (Families.mul_mono le_rfl hj) le_rfl)
      rw [eq]
      apply finite_closed_exists
      intro j
      by_cases h : E ≤ i*j*i
      · simp only [h,and_true]
        exact upper_closed S.hi S.μ S.fibers j
      simp [h]
    simp only [sources]
    apply IsClosed.union (hs E)
    apply IsClosed.inter (isClosed_eq (continuous_id.mul continuous_id) continuous_id)
    apply finite_closed_exists
    intro i
    by_cases h : i*i=i
    · simp only [h,true_and]
      exact (hs i).inter (hq i)
    simp [h]

theorem first_application (R : Precision W) (sim : Simon R M (Families M)) :
    upperFull S.D S.hi S.μ := by
  let data : Data W M (Families M) := {
    R := R
    op := S.D.openMul
    F := atomGraph S.D S.μ
    compact := fun m => (atoms_closed S.D).inter (S.fibers m)
    P := S.Qval
    closed := upper_closed S.hi S.μ S.fibers
    mul := upper_mul S.law₂ S.μ S.mul
    mono := Families.mul_mono }
  exact data.two_precisions sim

theorem second_application (R : Precision W) (K : ℕ)
    (sim : Simon R (M × Families M) (S.RangeP K)) : S.lowerFull K := by
  intro k _
  let data : Data W (M × Families M) (S.RangeP K) := {
    R := R
    op := S.D.openMul
    F := S.graph k
    compact := fun b => (S.fibers b.1).inter (S.sources_closed k b.2)
    P := S.imageP K
    closed := fun i => S.P_closed K i.val
    mul := fun x y => (S.image_mul K x y).symm
    mono := fun {_ _ _ _} h k => lower_mono h k }
  intro w b h
  have ht := data.two_precisions sim w b h
  apply stages_raise _ (S.image_card K)
  exact stages_transport (J := lowerAlg M K) (Q := S.Pval K)
    (fun i : S.RangeP K => i.val) S.image_valid (fun _ _ h => h)
    (fun _ _ => rfl) (fun _ => rfl) ht

theorem pointlike_iff (R : Precision W)
    (high : Simon R M (Families M)) (low : ∀ K, Simon R (M × Families M) (S.RangeP K))
    {ω : W → W} (power : S.Powers ω) {U : Set M} (hn : U.Nonempty) :
    Pointlike S.hi S.μ U ↔ hasCertificate S.atoms S.alph U :=
  (S.certificate_iff (S.first_application R high)
    (fun k _ => S.second_application R k (low k)) power hn).symm

end Setting
end Covering
