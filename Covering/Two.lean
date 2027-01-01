module

public import Covering.Heights

@[expose] public section
open Set
namespace Covering
variable {W B D : Type} [Monoid W] [TopologicalSpace W] [Monoid B] [Monoid D] [PartialOrder D]

namespace Data
variable (S : Data W B D)

theorem approx_hull {x : W} {b : B} (hx : semihull S.F x b) (n : ℕ) :
    ∃ y, S.R.near n x y ∧ Plus (fun z : W × B => S.F z.1 z.2) (y,b) := by
  let T (x : W) (b : B) := ∃ y, S.R.near n x y ∧ Plus (fun z : W × B => S.F z.1 z.2) (y,b)
  have ht : Semiclosed T := by
    constructor
    · intro c
      rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
      intro z hz
      refine ⟨_,?_,S.R.opens n z,S.R.refl _ _⟩
      intro w hw
      rintro ⟨v,hv,h⟩
      exact hz ⟨v,S.R.trans hw hv,h⟩
    rintro u v a c ⟨i,hi,h⟩ ⟨j,hj,k⟩
    exact ⟨i*j,S.R.mul hi hj,h.append k⟩
  exact hx T ht fun u _ h => ⟨u,S.R.refl _ _,.one h⟩

variable [Finite B] [Finite D] [CompactSpace W] [FirstCountableTopology W] [ContinuousMul W]
  [T2Space W]

theorem recover (sim : Simon S.R B D) {x : W} {b : B} (hx : semihull S.F x b) :
    S.stage (heightJ (univ : Set D)) x b (S.P x) := by
  have hit (n : ℕ) : ∃ v, S.R.near n x v ∧ S.stage (heightJ (univ : Set D)) v b (S.P x) := by
    obtain ⟨d,nd,h⟩ := S.ideal_induction sim (heightJ (univ : Set D)) 0 n
    obtain ⟨l,dl,hl⟩ := S.initial_control d
    obtain ⟨t,lt,ht⟩ := h l dl
    obtain ⟨y,hy,hg⟩ := S.approx_hull hx t
    have input : Plus (S.small 0 d l (heightJ (univ : Set D))) (y,b) := by
      apply hg.map
      intro z hz
      obtain ⟨e,he⟩ := hl _ _ hz
      exact ⟨e,he,heightJ_mono (subset_univ _)⟩
    obtain ⟨e,⟨v,hv,hs⟩,hb⟩ := ht _ input
    rw [zero_add] at hs
    exact ⟨v,S.R.trans (S.R.weaken (nd.trans (dl.trans lt)) hy) hv,
      (S.sat _).down hs (mem_univ _) (hb x (S.R.symm hy))⟩
  apply closure_minimal (Subset.rfl) ((S.sat (heightJ (univ : Set D))).closed b (S.P x))
  rw [mem_closure_iff]
  intro U ho hU
  obtain ⟨n,hn⟩ := S.R.basis x U ho hU
  obtain ⟨v,hv,hs⟩ := hit n
  exact ⟨v,hn v hv,hs⟩

theorem two_precisions (sim : Simon S.R B D) :
    FullAt (fullAlgebra D) S.F S.P (Nat.card (B × D)) := by
  intro w b h
  have le := Nat.card_le_card_of_injective (fun x : D => ((1 : B),x))
    (fun _ _ h => congrArg Prod.snd h)
  exact S.stage_raise (S.recover sim h) ((heightJ_card _).trans le)

end Data
end Covering
