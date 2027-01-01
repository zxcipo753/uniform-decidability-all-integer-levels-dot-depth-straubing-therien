module

public import Covering.Pol

@[expose] public section
open Set
namespace Covering
namespace Free

variable {A : Type} [Finite A] {B : Tests (Word A)}

theorem negative_rectangle (g : Gap B) {U : Lang A} (h : U ∈ B.sets)
    (x y : Word A) (hxy : x*y ∉ U) :
    ∃ P Q, B.Boolean P ∧ B.Boolean Q ∧ x ∈ P ∧ y ∈ Q ∧
      ∀ a ∈ P, ∀ b ∈ Q, a*b ∉ U := by
  classical
  let I := {p : Word A × Word A // p.1*p.2 ∈ U}
  have pick (i : I) := g.split h i.property
  choose P hp Q hq hi hj sub using pick
  let V (i : I) := P i ×ˢ Q i
  have hc : IsClosed {p : Word A × Word A | p.1*p.2 ∈ U} :=
    (B.clopen U h).isClosed.preimage (continuous_fst.mul continuous_snd)
  obtain ⟨s,hs⟩ := hc.isCompact.elim_finite_subcover V
    (fun i => (B.clopen _ (hp i)).isOpen.prod (B.clopen _ (hq i)).isOpen)
    (fun p hm => mem_iUnion.mpr ⟨⟨p,hm⟩,hi _,hj _⟩)
  let L (i : I) := if x ∈ P i then (univ : Lang A) else (P i)ᶜ
  let R (i : I) := if x ∈ P i then (Q i)ᶜ else (univ : Lang A)
  have lb (i) : B.Boolean (L i) := by
    unfold L
    split
    · exact .top
    exact .compl (.test (hp i))
  have rb (i) : B.Boolean (R i) := by
    unfold R
    split
    · exact .compl (.test (hq i))
    exact .top
  refine ⟨_,_,B.bool_meet L lb s,B.bool_meet R rb s,?_,?_,?_⟩
  · exact mem_iInter₂.mpr fun i _ => by unfold L; split <;> simp_all only [mem_univ,mem_compl_iff,not_false_eq_true]
  · apply mem_iInter₂.mpr
    intro i _
    unfold R
    split
    · rename_i hx
      exact fun hy => hxy (sub i ⟨x,hx,y,hy,rfl⟩)
    exact mem_univ _
  intro a ha b hb e
  obtain ⟨i,his,ha',hb'⟩ := mem_iUnion₂.mp (hs (show (a,b) ∈ {p : Word A × Word A | p.1*p.2 ∈ U} from e))
  have l := mem_iInter₂.mp ha i his
  have r := mem_iInter₂.mp hb i his
  unfold L at l
  unfold R at r
  split at l <;> rename_i hx
  · rw [ite_eq_left hx] at r
    exact r hb'
  exact l ha'

theorem bool_rectangle (g : Gap B) {U : Lang A} (h : B.Boolean U) (x y : Word A) :
    ∃ P Q, B.Boolean P ∧ B.Boolean Q ∧ x ∈ P ∧ y ∈ Q ∧
      ∀ a ∈ P, ∀ b ∈ Q, (a*b ∈ U ↔ x*y ∈ U) := by
  induction h with
  | top => exact ⟨_,_,.top,.top,mem_univ _,mem_univ _,fun _ _ _ _ => Iff.rfl⟩
  | @test U h =>
    by_cases hxy : x*y ∈ U
    · obtain ⟨P,hp,Q,hq,hx,hy,h⟩ := g.split h hxy
      exact ⟨P,Q,.test hp,.test hq,hx,hy,fun a ha b hb =>
        iff_of_true (h ⟨a,ha,b,hb,rfl⟩) hxy⟩
    obtain ⟨P,Q,hp,hq,hx,hy,h⟩ := negative_rectangle g h x y hxy
    exact ⟨P,Q,hp,hq,hx,hy,fun a ha b hb => iff_of_false (h a ha b hb) hxy⟩
  | inter _ _ ih ik =>
    obtain ⟨P,Q,hp,hq,hx,hy,h⟩ := ih
    obtain ⟨L,R,hl,hr,ha,hb,k⟩ := ik
    exact ⟨_,_,.inter hp hl,.inter hq hr,⟨hx,ha⟩,⟨hy,hb⟩,fun a u b v =>
      and_congr (h a u.1 b v.1) (k a u.2 b v.2)⟩
  | compl _ ih =>
    obtain ⟨P,Q,hp,hq,hx,hy,h⟩ := ih
    exact ⟨P,Q,hp,hq,hx,hy,fun a ha b hb => not_congr (h a ha b hb)⟩

theorem bool_gap (g : Gap B) : Gap (bool B) := by
  refine ⟨Tests.Boolean.top,fun h k => Tests.Boolean.inter h k,?_⟩
  intro U x y hu h
  obtain ⟨P,Q,hp,hq,hx,hy,k⟩ := bool_rectangle g hu x y
  refine ⟨P,hp,Q,hq,hx,hy,?_⟩
  rintro _ ⟨a,ha,b,hb,rfl⟩
  exact (k a ha b hb).mpr h

omit [Finite A] in
theorem refine_bool {x y : Word A} (h : (pol (bool B)).compare.rel x y) :
    B.compare.Same x y := by
  refine ⟨fun U hu => h U (pol_gap_mem (Tests.Boolean.test hu)),?_⟩
  intro U hu hy
  by_contra hx
  exact h Uᶜ (pol_gap_mem (Tests.Boolean.compl (Tests.Boolean.test hu))) hx hy

end Free
end Covering
