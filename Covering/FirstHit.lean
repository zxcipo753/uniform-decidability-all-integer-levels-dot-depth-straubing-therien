module

public import Covering.Alternation

@[expose] public section
open Set Sum
namespace Covering
namespace Free
namespace Alt

variable {A Q : Type} [Finite A] [Fintype Q]

def bit (k : ℕ) := decide (k%2=1)

theorem flip (k : ℕ) : bit k ≠ bit (k+1) := by
  unfold bit; simp; omega

def Chain (D : DFA A Q) (n m : ℕ) (f : ℕ → Word A) :=
  (∀ b k, k < m → (positive b A n).compare.rel (f k) (f (k+1))) ∧
  ∀ k, k ≤ m → (run D (f k) D.start ∈ D.accept ↔ bit k=true)

theorem boolean_rank {W : Type} [TopologicalSpace W] (B : Tests W) {U} (h : B.Boolean U) :
    ∃ (r : W → ℕ) (c : ℕ), (∀ x, r x ≤ c) ∧
      ∀ x y, B.compare.rel x y → r x ≤ r y ∧ (r x=r y → (x ∈ U ↔ y ∈ U)) := by
  classical
  induction h with
  | top => exact ⟨fun _ => 0,0,fun _ => le_rfl,fun _ _ _ => ⟨le_rfl,fun _ => Iff.rfl⟩⟩
  | @test U k =>
    refine ⟨fun x => if x ∈ U then 1 else 0,1,fun _ => by dsimp only; split <;> omega,?_⟩
    intro x y le
    by_cases hx : x ∈ U
    · simp [hx,le _ k hx]
    by_cases hy : y ∈ U <;> simp [hx,hy]
  | compl _ ih =>
    obtain ⟨r,c,h,k⟩ := ih
    exact ⟨r,c,h,fun x y m => ⟨(k x y m).1,fun e => not_congr ((k x y m).2 e)⟩⟩
  | inter _ _ a b =>
    obtain ⟨r,c,h,k⟩ := a
    obtain ⟨s,d,g,l⟩ := b
    refine ⟨fun x => r x+s x,c+d,fun x => Nat.add_le_add (h x) (g x),?_⟩
    intro x y m
    obtain ⟨a1,a2⟩ := k x y m
    obtain ⟨b1,b2⟩ := l x y m
    exact ⟨Nat.add_le_add a1 b1,fun e => by dsimp only at e; exact and_congr (a2 (by omega)) (b2 (by omega))⟩

theorem not_boolean (D : DFA A Q) (n : ℕ)
    (many : ∀ m, ∃ f, Chain D n m f) (b : Basis) :
    {w | w ∈ D.accepts} ∉ hierarchy b A (n+1) := by
  rw [← test_trace,booleanLevel_succ]
  rintro ⟨U,hU,eq⟩
  change (positive b A n).Boolean U at hU
  have mem (x : Word A) : x ∈ U ↔ run D x D.start ∈ D.accept := by
    obtain ⟨l,hd,hu⟩ := dense.exists_mem_open
      ((((extend_run D).choose_spec.2.2 (run D x)).isOpen).inter
        (show IsOpen {z | z ∈ U ↔ x ∈ U} from by
          by_cases hx : x ∈ U
          · simpa [hx] using ((positive b A n).bool_clopen hU).isOpen
          simp only [hx,iff_false]; exact ((positive b A n).bool_clopen hU).isClosed.isOpen_compl))
          ⟨x,rfl,Iff.rfl⟩
    change run D (word l)=run D x at hd
    change word l ∈ U ↔ x ∈ U at hu
    rw [← hu,← hd,finite_run]
    exact show l ∈ trace U ↔ l ∈ {w | w ∈ D.accepts} by rw [eq]
  obtain ⟨r,c,bound,mono⟩ := boolean_rank _ hU
  obtain ⟨f,h,k⟩ := many (c+1)
  have grow (i) (hi : i ≤ c+1) : i ≤ r (f i) := by
    induction i with
    | zero => omega
    | succ i ih =>
      obtain ⟨le,imp⟩ := mono _ _ (h b i hi)
      have ne : r (f i) ≠ r (f (i+1)) := by
        intro e
        have same := imp e
        rw [mem,mem,k _ (by omega),k _ hi] at same
        exact flip i (Bool.eq_iff_iff.mpr same)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (lt_of_le_of_ne le ne))
  exact Nat.not_succ_le_self c ((grow _ le_rfl).trans (bound _))

theorem distinct_vertices {V : Type} [PartialOrder V] [Finite V] (m : ℕ)
    (f : Fin (m+1) → V) (h : Monotone f) (label : V → Bool)
    (readout : ∀ k, label (f k)=bit k.val) : m+1 ≤ Nat.card V := by
  have lt (i j : Fin (m+1)) (hij : i < j) : f i < f j := by
    let k : Fin (m+1) := ⟨i.val+1,by omega⟩
    have ne : f i ≠ f k := by
      intro e
      have a := congrArg label e
      rw [readout,readout] at a
      exact flip _ a
    exact lt_of_lt_of_le (lt_of_le_of_ne (h (show i ≤ k by exact Nat.le_succ _)) ne)
      (h (show k ≤ j by exact hij))
  have strict : StrictMono f := fun i j => lt i j
  simpa using Nat.card_le_card_of_injective f strict.injective

variable [DecidableEq A]

noncomputable def closeAt (D : DFA A Q) (b : Bool → A) (d : A) : DFA A (Q ⊕ Bool) := by
  classical
  exact {
    start := inl D.start
    step := fun s i => match s with
      | inr v => inr v
      | inl q => if i=d then inr false else if i=b true ∨ i=b false then
          (if q ∈ D.accept then inr (decide (i=b true)) else inl D.start)
          else inl (D.step q i)
    accept := {inr true}
  }

theorem first_hits (D : DFA A Q) (b : Bool → A) (d : A) {n S t z}
    (h : Pair D n S t z) (mb : ∀ v, b v ∉ S) (md : d ∉ S)
    (bd : ∀ v, b v≠d) (be : Function.Injective b) (m : ℕ) :
    ∃ f, Chain (closeAt D b d) n m f ∧ f 0 * f 0=f 0 := by
  classical
  obtain ⟨ht,hz,nt,az,le⟩ := h
  let E := closeAt D b d
  have sim (x : Word A) (hx : mask x ⊆ S) :
      run E x E.start = inl (run D x D.start) := by
    apply simulate D E x inl _ D.start
    intro q a ha
    have k : a ≠ d := fun e => md (e ▸ hx ha)
    have g (v) : a ≠ b v := fun e => mb v (e ▸ hx ha)
    simp [E,closeAt,k,g]
  have stay (x : Word A) (v) : run E x (inr v)=inr v :=
    fixed E x _ (by intros; simp [E,closeAt])
  have miss (v) : run E (t*word [b v]) E.start=E.start := by
    rw [run_mul,sim _ ht,letter_run]
    cases v <;> simp [E,closeAt,nt,bd]
  have hit (v) : run E (z*word [b v]) E.start=inr v := by
    rw [run_mul,sim _ hz,letter_run]
    cases v <;> simp [E,closeAt,az,bd,be.eq_iff]
  have build (l : ℕ) : ∃ g : ℕ → Word A,
      (∀ a k, k < l → (positive a A n).compare.rel (g k) (g (k+1))) ∧
      (∀ k, k ≤ l → run E (g k) E.start=inr (bit k)) := by
    induction l with
    | zero =>
      refine ⟨fun _ => word [d],by intros; omega,?_⟩
      intro k hk
      obtain rfl : k=0 := by omega
      rw [letter_run]
      simp [E,closeAt,bit]
    | succ l ih =>
      obtain ⟨g,hg,ag⟩ := ih
      let a := word [b (bit (l+1))]
      let f (i : ℕ) := if i ≤ l then t*a*g i else z*a*g l
      refine ⟨f,?_,?_⟩
      · intro u k hk
        have law := all_laws (A := A) u n
        let R := (positive u A n).compare
        by_cases i : k < l
        · simp only [f,ite_eq_left i.le,ite_eq_left (show k+1 ≤ l from i)]
          exact law.mul (R.refl _) (hg u k i)
        obtain rfl : k=l := by omega
        simp only [f,ite_eq_left le_rfl,ite_eq_right (Nat.not_succ_le_self _)]
        exact law.mul (law.mul (le _) (R.refl _)) (R.refl _)
      intro k hk
      by_cases i : k ≤ l
      · rw [show f k=t*a*g k from ite_eq_left i,run_mul,miss]
        exact ag k i
      obtain rfl : k=l+1 := by omega
      rw [show f (l+1)=z*a*g l from ite_eq_right i,run_mul,hit,stay]
  obtain ⟨g,hg,ag⟩ := build m
  obtain ⟨p,ip,lp⟩ := omega_limit (g 0)
  obtain ⟨r,hr,_⟩ := omega_inverse lp
  refine ⟨fun k => g k*r,⟨fun a k hk => (all_laws a n).mul (hg a k hk)
    ((positive a A n).compare.refl _),?_⟩,by dsimp only; rw [hr,ip]⟩
  intro k hk
  change run E (g k*r) E.start=inr true ↔ _
  rw [run_mul,ag _ hk,stay]
  simp

abbrev Letters (n : ℕ) := Bool ⊕ Fin n ⊕ Bool ⊕ Unit

theorem alternating_dfa (n : ℕ) :
    Nat.card (Letters n)=n+1+4 ∧
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA (Letters n) Q), Nat.card Q=2*(n+1)+2 ∧
      (∀ m, ∃ f, Chain D n m f ∧ f 0*f 0=f 0) ∧
      ∀ b, {w | w ∈ D.accepts} ∉ hierarchy b (Letters n) (n+1) := by
  constructor
  · unfold Letters
    rw [Nat.card_sum,Nat.card_sum,Nat.card_sum,Nat.card_fin,bool_size,show Nat.card Unit=1 by rw [Nat.card_eq_fintype_card]; rfl]
    omega
  let a : Letters n := inl true
  let c : Letters n := inl false
  let b (v : Bool) : Letters n := inr (inr (inl v))
  let d : Letters n := inr (inr (inr ()))
  let g (i : Fin n) : Letters n := inr (inl i)
  let l := (List.finRange n).map g
  have sz : l.length=n := by simp [l]
  obtain ⟨Q,f,D,t,z,size,h⟩ := pair_family a c (by simp [a,c]) l
    ((List.nodup_finRange n).map (show Function.Injective g by intros i j e; simpa [g] using e))
    (by simp [a,l,g]) (by simp [c,l,g])
  rw [sz] at h size
  have k := first_hits D b d h (by simp [b,a,c,l,g]) (by simp [d,a,c,l,g])
    (by simp [b,d]) (by intros i j e; simpa [b] using e)
  refine ⟨Q ⊕ Bool,inferInstance,closeAt D b d,?_,k,
    not_boolean _ n (fun m => (k m).imp fun _ x => x.1)⟩
  rw [Nat.card_sum,bool_size,size]

end Alt
end Free
end Covering
