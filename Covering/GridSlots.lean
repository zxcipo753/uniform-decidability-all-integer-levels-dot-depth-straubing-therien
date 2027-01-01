module

public import Covering.GridHit

@[expose] public section
open Set Sum
namespace Covering
namespace Free
namespace Alt

variable {A Q : Type} [Finite A] [Fintype Q] [DecidableEq A]
variable (D : DFA A Q) (b : Bool → A) (d : A) (a : Basis) (n : ℕ)

def rigid (x : Word A) := ∀ y z, (positive a A n).compare.rel x y →
  (positive a A n).compare.Same y z → run D y D.start=run D z D.start

omit [DecidableEq A] in
theorem cuts {x t y : Word A} {i : A}
    (h : (positive a A (n+1)).compare.rel (x*word [i]*t) y) :
    let R := (positive a A (n+1)).compare
    ∃ u v, R.rel x u ∧ R.rel t v ∧
      ∀ z, R.Same y z → ∃ w r, w*word [i]*r=z ∧ R.Same u w ∧ R.Same v r := by
  let R := (positive a A (n+1)).compare
  have L := all_laws (A := A) a (n+1)
  obtain ⟨p,v,hp,hv,hk,split⟩ := L.common_cut h
  obtain ⟨u,s,hu,hs,he,sub⟩ := L.common_cut hp
  refine ⟨u,v,hu,hv,?_⟩
  intro z hz
  obtain ⟨q,r,eq,k,l⟩ := split z ⟨hz.2,hz.1⟩
  obtain ⟨w,j,ew,g,m⟩ := sub q ⟨k.2,k.1⟩
  have e : j=word [i] := simple_all a _ (.inr (by omega)) _ ⟨[i],rfl,le_rfl⟩ j
    (R.trans hs m.1)
  subst j
  exact ⟨w,r,by rw [ew,eq],g,l⟩

theorem rigid_end (t : Word A) :
    rigid (closeAt D b d) a (n+1) (word [d]*t) := by
  let E := closeAt D b d
  let R := (positive a A (n+1)).compare
  have aux (u) (h : R.rel (word [d]*t) u) : run E u E.start=inr false := by
    obtain ⟨p,v,rfl,k,_⟩ := (all_laws a _).lift h
    have e : p=word [d] := simple_all a _ (.inr (by omega)) _ ⟨[d],rfl,le_rfl⟩ p k
    rw [e,run_mul,letter_run,show E.step E.start d=inr false by simp [E,closeAt],absorbing]
  intro y z h k
  exact (aux y h).trans (aux z (R.trans h k.1)).symm

theorem rigid_slot (test : accepts D ∈ (positive a A (n+1)).sets)
    (bd : ∀ v, b v≠d) (x t : Word A) (i : Bool) (hx : x ∈ clean b d)
    (ht : rigid (closeAt D b d) a (n+1) t) :
    rigid (closeAt D b d) a (n+1) (x*word [b i]*t) := by
  classical
  let R := (positive a A (n+1)).compare
  let E := closeAt D b d
  intro y z h k
  obtain ⟨u,v,hu,hv,cut⟩ := cuts a n h
  obtain ⟨w,r,rfl,gw,gr⟩ := cut y ⟨R.refl _,R.refl _⟩
  obtain ⟨s,l,rfl,gs,gl⟩ := cut z k
  have run' (o p) (g : R.Same u o) :
      run E (o*word [b i]*p) E.start =
      if u ∈ accepts D then inr (decide (b i=b true)) else run E p E.start := by
    have le := R.trans hu g.1
    have m : o ∈ clean b d :=
      ⟨⟨no_new a n le _ hx.1.1,no_new a n le _ hx.1.2⟩,no_new a n le _ hx.2⟩
    have eq : u ∈ accepts D ↔ run D o D.start ∈ D.accept := ⟨g.1 _ test,g.2 _ test⟩
    have cl : b i=b true ∨ b i=b false := by cases i <;> simp
    rw [run_mul,run_mul,show E.start=inl D.start from rfl,run_clean D _ _ _ m,letter_run]
    by_cases e : u ∈ accepts D
    · rw [ite_eq_left e,show E.step (inl (run D o D.start)) (b i)=inr (decide (b i=b true))
        by simp [E,closeAt,bd,cl,eq.mp e],absorbing]
    rw [ite_eq_right e,show E.step (inl (run D o D.start)) (b i)=E.start
      by simp [E,closeAt,bd,cl,mt eq.mpr e]]
    rfl
  have e := ht r l (R.trans hv gr.1) ⟨R.trans gr.2 gl.1,R.trans gl.2 gr.1⟩
  rw [run' _ _ gw,run' _ _ gs,e]

end Alt
end Free
end Covering
