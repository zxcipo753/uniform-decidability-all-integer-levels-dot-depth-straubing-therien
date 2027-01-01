module

public import Covering.GridRealization
public import Covering.FirstHit

@[expose] public section
open Set Sum
namespace Covering
namespace Free
namespace Alt

variable {A Q : Type} [Finite A] [Fintype Q] [DecidableEq A]

def accepts (D : DFA A Q) : Lang A := {x | run D x D.start ∈ D.accept}

omit [DecidableEq A] [Finite A] in
theorem accepts_closed (D : DFA A Q) : IsClopen (accepts D) := by
  let S := {f : Q → Q | f D.start ∈ D.accept}
  have e : accepts D = ⋃ f : S, {x | run D x=f.val} := by
    ext x
    exact ⟨fun h => mem_iUnion.mpr ⟨⟨_,h⟩,rfl⟩,fun h => by
      obtain ⟨f,hf⟩ := mem_iUnion.mp h
      change run D x D.start ∈ D.accept
      rw [show run D x=f.val from hf]
      exact f.property⟩
  rw [e]
  exact ⟨isClosed_iUnion_of_finite (fun f => ((extend_run D).choose_spec.2.2 f.val).isClosed),
    isOpen_iUnion (fun f => ((extend_run D).choose_spec.2.2 f.val).isOpen)⟩

omit [DecidableEq A] in
theorem has_letter (b : Basis) (n) (i : A) :
    {x | i ∈ mask x} ∈ (positive b A n).sets := by
  have e : {x | i ∈ mask x} = subseqLang [i] :=
    Set.ext fun x => (Input.alphabet.letter i x).symm
  rw [e]
  exact pol_mark i (pol_gap_mem (all_gaps b n).top) (pol_gap_mem (all_gaps b n).top)

omit [DecidableEq A] in
theorem avoid (b : Basis) (n) (i : A) :
    {x | i ∉ mask x} ∈ (booleanLevel b A (n+1)).sets := by
  rw [booleanLevel_succ]
  exact Tests.Boolean.compl (.test (has_letter b n i))

omit [DecidableEq A] in
theorem no_new (b : Basis) (n) {x y : Word A}
    (h : (positive b A (n+1)).compare.rel x y) (i) (m : i ∉ mask x) :
    i ∉ mask y := h _ (pol_gap_mem (avoid b n i)) m

theorem first_positive (a : A) (b : Basis) : accepts (first a) ∈ (positive b A 0).sets := by
  have e : accepts (first a) = {x | a ∈ mask x} := by
    apply clopen_ext (accepts_closed _) ((positive b A 0).clopen _ (has_letter b 0 a))
    intro l
    change run _ (word l) _ = true ↔ a ∈ Input.alphabet.alph (word l)
    rw [finite_run,Input.alphabet.finite]
    change (first a).evalFrom false l=true ↔ a ∈ l
    have aux (w) : (first a).evalFrom true w=true := by
      induction w with
      | nil => rfl
      | cons i l ih =>
        rw [DFA.evalFrom_cons,show (first a).step true i=true by simp [first]]
        exact ih
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [DFA.evalFrom_cons,List.mem_cons]
      by_cases h : i=a
      · subst i; rw [show (first a).step false a=true by simp [first],aux]; simp
      rw [show (first a).step false i=false by simp [first,h]]
      simpa [Ne.symm h] using ih
  rw [e]
  exact has_letter _ _ _

variable (D : DFA A Q) (e : A)

theorem gap_sim {x : Word A} (h : e ∉ mask x) (q) :
    run (nextTest D e) x (inl q) = inl (run D x q) := by
  apply simulate D (nextTest D e) x inl _ q
  intro s i hi
  have k : i≠e := fun k => h (k ▸ hi)
  simp [nextTest,k]

theorem won (x : Word A) : run (nextTest D e) x (inr true) = inr true :=
  fixed _ _ _ (by intros; simp [nextTest])

theorem gap_sound (p x y : Word A) (h : e ∉ mask x) (k : x ∉ accepts D) :
    (p*word [e])*(x*word [e]*y) ∈ accepts (nextTest D e) := by
  classical
  let E := nextTest D e
  have either : run E (p*word [e]) E.start = inl D.start ∨
      run E (p*word [e]) E.start = inr true := by
    rw [run_mul,letter_run]
    cases run E p E.start with
    | inl q => by_cases g : q ∈ D.accept <;> simp [E,nextTest,g]
    | inr i => cases i <;> simp [E,nextTest]
  change run E _ E.start=inr true
  rw [run_mul]
  rcases either with g|g
  · change run D x D.start ∉ D.accept at k
    rw [g,run_mul,run_mul,gap_sim D e h,letter_run,show E.step (inl (run D x D.start)) e=inr true by simp [E,nextTest,k],won]
  rw [g,won]

def gapLanguage := mark univ e (mark ({x | e ∉ mask x} ∩ (accepts D)ᶜ) e univ)

theorem gap_complete (l : List A) :
    let E := nextTest D e
    let z := run E (word l) E.start
    (z=inr true → word l ∈ gapLanguage D e) ∧
    ∀ q, z=inl q → ∃ p x : Word A, word l=p*word [e]*x ∧
      e ∉ mask x ∧ run D x D.start=q := by
  classical
  let E := nextTest D e
  induction l using List.reverseRecOn with
  | nil => simp [finite_run,nextTest]
  | append_singleton l i ih =>
    dsimp only at ih ⊢
    rw [word_append,run_mul,letter_run]
    by_cases old : run E (word l) E.start=inr true
    · obtain ⟨p,_,_,⟨x,h,y,_,rfl⟩,eq⟩ := ih.1 old
      change (E.step (run E _ E.start) _ = _ → _) ∧ _
      rw [old,show E.step (inr true) i=inr true by simp [E,nextTest]]
      refine ⟨fun _ => ⟨p,mem_univ _,_,⟨x,h,y*word [i],mem_univ _,rfl⟩,?_⟩,by simp⟩
      rw [← eq]; simp only [mul_assoc]
    by_cases hi : i=e
    · subst i
      constructor
      · intro h
        have aux : ∃ q, run E (word l) E.start=inl q ∧ q ∉ D.accept := by
          change E.step (run E (word l) E.start) e=inr true at h
          cases g : run E (word l) E.start with
          | inr v =>
            rw [g] at h old
            cases v <;> simp [E,nextTest] at h old
          | inl q =>
            refine ⟨q,rfl,?_⟩
            intro k
            rw [g] at h
            simp [E,nextTest,k] at h
        obtain ⟨q,g,m⟩ := aux
        obtain ⟨p,x,eq,he,hq⟩ := ih.2 q g
        exact ⟨p,mem_univ _,_,⟨x,⟨he,fun u => m (hq ▸ u)⟩,1,mem_univ _,rfl⟩,
          by rw [eq,mul_one,mul_assoc (p*word [e])]⟩
      intro q h
      have eql : q=D.start := by
        change E.step (run E (word l) E.start) e=inl q at h
        cases g : run E (word l) E.start with
        | inl r =>
          rw [g] at h
          by_cases k : r ∈ D.accept <;> simp [E,nextTest,k] at h
          exact h.symm
        | inr v =>
          rw [g] at h
          cases v <;> simp [E,nextTest] at h
          exact h.symm
      exact ⟨word l,1,(mul_one _).symm,by simp [mask,Input.alphabet.alph_one],
        (finite_run D [] _).trans eql.symm⟩
    change (E.step (run E (word l) E.start) _ = _ → _) ∧
      ∀ q, E.step (run E (word l) E.start) _ = _ → _
    cases g : run E (word l) E.start with
    | inr v =>
      cases v
      · simp [E,nextTest,hi]
      exact (old g).elim
    | inl q =>
      rw [show E.step (inl q) i=inl (D.step q i) by simp [E,nextTest,hi]]
      obtain ⟨p,x,k,m,a⟩ := ih.2 _ g
      refine ⟨by simp,?_⟩
      rintro _ h
      cases h
      exact ⟨p,x*word [i],by rw [k,mul_assoc],by simp [mask_mul,mask_one,m,Ne.symm hi],
        by rw [run_mul,a,letter_run]⟩

theorem next_positive (a : Basis) (n : ℕ) (h : accepts D ∈ (positive a A n).sets) :
    accepts (nextTest D e) ∈ (positive a A (n+1)).sets := by
  have top : (univ : Lang A) ∈ (positive a A (n+1)).sets :=
    pol_gap_mem (all_gaps a _).top
  have g : gapLanguage D e ∈ (positive a A (n+1)).sets :=
    pol_mark e top (pol_mark e (pol_gap_mem ((all_gaps a _).inter (avoid a n e)
      (Tests.Boolean.compl (.test h)))) top)
  have eq : accepts (nextTest D e)=gapLanguage D e := by
    apply clopen_ext (accepts_closed _) ((positive a A _).clopen _ g)
    intro w
    refine ⟨(gap_complete D e w).1,?_⟩
    rintro ⟨p,_,_,⟨x,⟨m,k⟩,y,_,rfl⟩,hxy⟩
    rw [← hxy]
    exact gap_sound D e p x y m k
  rwa [eq]

theorem positive_pair (a c : A) (ne : c≠a) (l : List A) (dist : l.Nodup)
    (ha : a ∉ l) (hc : c ∉ l) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA A Q) (t z : Word A), Nat.card Q=2*(l.length+1) ∧
      Pair D l.length (insert a (insert c {x | x ∈ l})) t z ∧
      ∀ u, accepts D ∈ (positive u A l.length).sets := by
  induction l with
  | nil =>
    obtain ⟨t,z,h⟩ := start_pair a c ne
    exact ⟨Bool,inferInstance,first a,t,z,bool_size,by simpa using h,first_positive a⟩
  | cons e l ih =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at dist ha hc
    obtain ⟨Q,f,D,t,z,sz,h,pos⟩ := ih dist.2 ha.2 hc.2
    obtain ⟨u,v,k⟩ := step_pair D e h (by simp [Ne.symm ha.1,Ne.symm hc.1,dist.1])
    refine ⟨Q ⊕ Bool,inferInstance,nextTest D e,u,v,?_,?_,fun w => next_positive D e w _ (pos _)⟩
    · rw [Nat.card_sum,bool_size,sz,List.length_cons]; omega
    have eq : insert a (insert c {x | x ∈ e::l}) =
        insert e (insert a (insert c {x | x ∈ l})) := by ext; simp; tauto
    rw [eq]
    exact k

end Alt
end Free
end Covering
