module

public import Covering.GridGap

@[expose] public section
open Set Sum
namespace Covering
namespace Free
namespace Alt

variable {A Q : Type} [Finite A] [Fintype Q] [DecidableEq A]
variable (D : DFA A Q) (b : Bool → A) (d : A)

def clean : Lang A := {x | d ∉ mask x} ∩ {x | b true ∉ mask x} ∩ {x | b false ∉ mask x}

def suffixBlock (H : Lang A) := H ∪ mark univ (b true) H ∪ mark univ (b false) H

def good := suffixBlock b (clean b d ∩ accepts D)

def done := {x | d ∈ mask x} ∪ mark (good D b d) (b true) univ ∪
  mark (good D b d) (b false) univ

def outcome := mark ((done D b d)ᶜ ∩ good D b d) (b true) univ

theorem absorbing (x : Word A) (v) : run (closeAt D b d) x (inr v)=inr v :=
  fixed _ _ _ (by intros; simp [closeAt])

theorem run_clean (x : Word A) (h : x ∈ clean b d) (q) :
    run (closeAt D b d) x (inl q)=inl (run D x q) := by
  apply simulate D (closeAt D b d) x inl _ q
  intro r i hi
  have k : i≠d := fun e => h.1.1 (e ▸ hi)
  have l : i≠b true := fun e => h.1.2 (e ▸ hi)
  have m : i≠b false := fun e => h.2 (e ▸ hi)
  simp [closeAt,k,l,m]

theorem pending_good (x : Word A) (h : x ∈ good D b d) (q)
    (e : run (closeAt D b d) x (inl D.start)=inl q) : q ∈ D.accept := by
  let E := closeAt D b d
  have aux (p y : Word A) (v : Bool) (k : y ∈ clean b d ∩ accepts D)
      (f : run E (p*word [b v]*y) (inl D.start)=inl q) : q ∈ D.accept := by
    rw [run_mul,run_mul,letter_run] at f
    have cases' : E.step (run E p (inl D.start)) (b v)=inl D.start ∨
        ∃ w, E.step (run E p (inl D.start)) (b v)=inr w := by
      cases run E p (inl D.start) with
      | inr w => exact .inr ⟨w,rfl⟩
      | inl r =>
        have m : b v=b true ∨ b v=b false := by cases v <;> simp
        by_cases e : b v=d
        · exact .inr ⟨false,by simp [E,closeAt,e]⟩
        by_cases a : r ∈ D.accept
        · exact .inr ⟨decide (b v=b true),by simp [E,closeAt,e,m,a]⟩
        exact .inl (by simp [E,closeAt,e,m,a])
    rcases cases' with g|⟨w,g⟩
    · rw [g,run_clean _ _ _ _ k.1] at f
      exact (Sum.inl.inj f) ▸ (show run D y D.start ∈ D.accept from k.2)
    rw [g,absorbing] at f
    contradiction
  rcases h with (k|⟨p,_,y,k,rfl⟩)|⟨p,_,y,k,rfl⟩
  · rw [run_clean _ _ _ _ k.1] at e
    exact (Sum.inl.inj e) ▸ (show run D x D.start ∈ D.accept from k.2)
  · exact aux p y true k e
  exact aux p y false k e

theorem done_terminal (x : Word A) (h : x ∈ done D b d) :
    ∃ v, run (closeAt D b d) x (inl D.start)=inr v := by
  let E := closeAt D b d
  have aux (p y : Word A) (i : A) (k : i=d ∨ (i=b true ∨ i=b false) ∧ p ∈ good D b d) :
      ∃ v, run E (p*word [i]*y) (inl D.start)=inr v := by
    simp only [run_mul,letter_run]
    cases g : run E p (inl D.start) with
    | inr w => exact ⟨w,absorbing D b d y w⟩
    | inl q =>
      by_cases l : i=d
      · subst i
        rw [show E.step (inl q) d=inr false by simp [E,closeAt]]
        exact ⟨_,absorbing D b d y _⟩
      obtain ⟨m,a⟩ := k.resolve_left l
      have u := pending_good D b d p a q g
      rw [show E.step (inl q) i=inr (decide (i=b true)) by simp [E,closeAt,l,m,u]]
      exact ⟨_,absorbing D b d y _⟩
  rcases h with (k|⟨p,h,y,_,rfl⟩)|⟨p,h,y,_,rfl⟩
  · obtain ⟨p,_,y,_,rfl⟩ := (Input.alphabet.letter d x).mpr k
    exact aux _ _ _ (.inl rfl)
  · exact aux _ _ _ (.inr ⟨.inl rfl,h⟩)
  exact aux _ _ _ (.inr ⟨.inr rfl,h⟩)


def describe (x : Word A) : Q ⊕ Bool → Prop
  | inr v => x ∈ done D b d ∧ (v=true → x ∈ outcome D b d)
  | inl q => ∃ y, y ∈ clean b d ∧ run D y D.start=q ∧
      (x=y ∨ ∃ p v, x=p*word [b v]*y)

theorem describe_step (x : Word A) (i : A)
    (h : describe D b d x (run (closeAt D b d) x (inl D.start))) :
    describe D b d (x*word [i]) (run (closeAt D b d) (x*word [i]) (inl D.start)) := by
  classical
  let E := closeAt D b d
  rw [run_mul,letter_run]
  change describe _ _ _ _ (E.step (run E x (inl D.start)) i)
  change describe _ _ _ _ (run E x (inl D.start)) at h
  have empty' : 1 ∈ clean b d := by simp [clean,mask,Input.alphabet.alph_one]
  cases g : run E x (inl D.start) with
  | inr v =>
    rw [g,describe] at h
    change x*word [i] ∈ done D b d ∧ (v=true → x*word [i] ∈ outcome D b d)
    have more (U : Lang A) (a) (t : x ∈ mark U a univ) : x*word [i] ∈ mark U a univ := by
      obtain ⟨p,k,y,_,rfl⟩ := t
      exact ⟨p,k,y*word [i],mem_univ _,(mul_assoc _ _ _).symm⟩
    refine ⟨?_,fun k => more _ _ (h.2 k)⟩
    rcases h.1 with (m|m)|m
    · exact .inl (.inl (by change d ∈ mask _; rw [mask_mul]; exact .inl m))
    · exact .inl (.inr (more _ _ m))
    exact .inr (more _ _ m)
  | inl q =>
    rw [g,describe] at h
    obtain ⟨y,hy,ky,z⟩ := h
    by_cases m : i=d
    · subst i
      rw [show E.step (inl q) d=inr false by simp [E,closeAt],describe]
      exact ⟨.inl (.inl (by change d ∈ mask _; simp [mask_mul,mask_one])),by simp⟩
    by_cases k : i=b true ∨ i=b false
    · by_cases a : q ∈ D.accept
      · have prev : x ∉ done D b d := by
          intro u
          obtain ⟨v,e⟩ := done_terminal D b d x u
          rw [e] at g
          contradiction
        have good' : x ∈ good D b d := by
          have r : y ∈ clean b d ∩ accepts D := ⟨hy,by change run D y D.start ∈ D.accept; rwa [ky]⟩
          rcases z with rfl|⟨p,v,rfl⟩
          · exact .inl (.inl r)
          cases v
          · exact .inr ⟨_,mem_univ _,_,r,rfl⟩
          exact .inl (.inr ⟨_,mem_univ _,_,r,rfl⟩)
        rw [show E.step (inl q) i=inr (decide (i=b true)) by simp [E,closeAt,m,k,a],describe]
        constructor
        · rcases k with rfl|rfl
          · exact .inl (.inr ⟨x,good',1,mem_univ _,mul_one _⟩)
          exact .inr ⟨x,good',1,mem_univ _,mul_one _⟩
        intro e
        rw [of_decide_eq_true e]
        exact ⟨x,⟨prev,good'⟩,1,mem_univ _,mul_one _⟩
      rw [show E.step (inl q) i=inl D.start by simp [E,closeAt,m,k,a],describe]
      refine ⟨1,empty',finite_run D [] _,.inr ⟨x,?_,?_⟩⟩
      · exact decide (i=b true)
      by_cases h : i=b true
      · simp [h]
      rw [decide_eq_false h,k.resolve_left h,mul_one]
    rw [show E.step (inl q) i=inl (D.step q i) by simp [E,closeAt,m,k],describe]
    refine ⟨y*word [i],?_,by rw [run_mul,ky,letter_run],?_⟩
    · simp [clean,mask_mul,mask_one,Ne.symm m,Ne.symm (not_or.mp k).1,Ne.symm (not_or.mp k).2]
      exact hy
    rcases z with rfl|⟨p,v,rfl⟩
    · exact .inl rfl
    exact .inr ⟨p,v,mul_assoc _ _ _⟩


theorem describe_finite (l : List A) :
    describe D b d (word l) (run (closeAt D b d) (word l) (inl D.start)) := by
  induction l using List.reverseRecOn with
  | nil =>
    rw [finite_run,DFA.evalFrom_nil,describe]
    exact ⟨word [],by simp [clean,mask,Input.alphabet.finite],finite_run D [] _,.inl rfl⟩
  | append_singleton l i ih =>
    rw [word_append]
    exact describe_step D b d _ _ ih

theorem outcome_iff (bd : b true≠d) (l : List A) :
    word l ∈ accepts (closeAt D b d) ↔ word l ∈ outcome D b d := by
  let E := closeAt D b d
  change run E (word l) (inl D.start)=inr true ↔ _
  constructor
  · intro e
    have k := describe_finite D b d l
    rw [e,describe] at k
    exact k.2 rfl
  rintro ⟨x,⟨live,h⟩,y,_,e⟩
  obtain ⟨u,v,_,hu,_⟩ := (words A).finite_cut e
  obtain ⟨w,z,_,hw,_⟩ := (words A).finite_cut hu.symm
  have k := describe_finite D b d w
  rw [show word w=x from hw] at k
  rw [← e,run_mul,run_mul,letter_run]
  cases g : run E x (inl D.start) with
  | inr r =>
    rw [g,describe] at k
    exact (live k.1).elim
  | inl q =>
    have r := pending_good D b d x h q g
    rw [show E.step (inl q) (b true)=inr true by simp [E,closeAt,bd,r],absorbing]

theorem first_hit_positive (bd : b true≠d) (a : Basis) (n : ℕ)
    (h : accepts D ∈ (positive a A (n+1)).sets) :
    accepts (closeAt D b d) ∈ (positive a A (n+2)).sets := by
  have G := all_gaps (A := A) a (n+1)
  have H := pol_gap G
  have top : (univ : Lang A) ∈ (positive a A (n+1)).sets := H.top
  have clean' : clean b d ∈ (booleanLevel a A (n+1)).sets :=
    G.inter (G.inter (avoid a n _) (avoid a n _)) (avoid a n _)
  have t := H.inter (pol_gap_mem clean') h
  have g : good D b d ∈ (positive a A (n+1)).sets :=
    pol_union (pol_union t (pol_mark _ top t)) (pol_mark _ top t)
  have dn : done D b d ∈ (positive a A (n+1)).sets :=
    pol_union (pol_union (has_letter a _ _) (pol_mark _ g top)) (pol_mark _ g top)
  have l : ((done D b d)ᶜ ∩ good D b d) ∈ (booleanLevel a A (n+2)).sets :=
    Tests.Boolean.inter (.compl (.test dn)) (.test g)
  have p : outcome D b d ∈ (positive a A (n+2)).sets :=
    pol_mark _ (pol_gap_mem l) (pol_gap_mem (all_gaps a _).top)
  rw [clopen_ext (accepts_closed _) ((positive a A _).clopen _ p) (outcome_iff D b d bd)]
  exact p

end Alt
end Free
end Covering
