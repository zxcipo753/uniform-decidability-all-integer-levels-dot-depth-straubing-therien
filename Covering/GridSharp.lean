module

public import Covering.GridSlots

@[expose] public section
open Set Sum
namespace Covering
namespace Free
namespace Alt

variable {A Q : Type} [Finite A] [Fintype Q]

variable [DecidableEq A]

theorem rigid_hits (D : DFA A Q) (b : Bool → A) (d : A) {n S t z}
    (h : Pair D n S t z) (large : 0 < n)
    (test : ∀ a, accepts D ∈ (positive a A n).sets) (mb : ∀ v, b v ∉ S) (md : d ∉ S)
    (bd : ∀ v, b v≠d) (be : Function.Injective b) (m : ℕ) :
    ∃ f, Chain (closeAt D b d) n m f ∧ f 0 * f 0=f 0 ∧
      ∀ a, rigid (closeAt D b d) a n (f 0) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero large.ne'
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
      (∀ a k, k < l → (positive a A (n+1)).compare.rel (g k) (g (k+1))) ∧
      (∀ k, k ≤ l → run E (g k) E.start=inr (bit k)) ∧
      ∀ a s, rigid E a (n+1) (g 0*s) := by
    induction l with
    | zero =>
      refine ⟨fun _ => word [d],by intros; omega,?_,fun a s => rigid_end D b d a n s⟩
      intro k hk
      obtain rfl : k=0 := by omega
      rw [letter_run]
      simp [E,closeAt,bit]
    | succ l ih =>
      obtain ⟨g,hg,ag,rg⟩ := ih
      let a := word [b (bit (l+1))]
      let f (i : ℕ) := if i ≤ l then t*a*g i else z*a*g l
      refine ⟨f,?_,?_,?_⟩
      case refine_3 =>
        intro u s
        rw [show f 0=t*a*g 0 from ite_eq_left (Nat.zero_le _),mul_assoc (t*a)]
        exact rigid_slot D b d u n (test u) bd t _ _ ⟨⟨fun h => md (ht h),
          fun h => mb true (ht h)⟩,fun h => mb false (ht h)⟩ (rg u s)
      · intro u k hk
        have law := all_laws (A := A) u (n+1)
        let R := (positive u A (n+1)).compare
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
  obtain ⟨g,hg,ag,rg⟩ := build m
  obtain ⟨p,ip,lp⟩ := omega_limit (g 0)
  obtain ⟨r,hr,_⟩ := omega_inverse lp
  refine ⟨fun k => g k*r,⟨fun a k hk => (all_laws a (n+1)).mul (hg a k hk)
    ((positive a A (n+1)).compare.refl _),?_⟩,by dsimp only; rw [hr,ip],fun a => rg a r⟩
  intro k hk
  change run E (g k*r) E.start=inr true ↔ _
  rw [run_mul,ag _ hk,stay]
  simp

theorem sharp_language (n : ℕ) (large : 0 < n) :
    Nat.card (Letters n)=n+1+4 ∧
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA (Letters n) Q), Nat.card Q=2*(n+1)+2 ∧
      (∀ m, ∃ f, Chain D n m f ∧ f 0*f 0=f 0 ∧ ∀ a, rigid D a n (f 0)) ∧
      (∀ a, accepts D ∈ (positive a (Letters n) (n+1)).sets) ∧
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
  obtain ⟨Q,f,D,t,z,size,h,pos⟩ := positive_pair a c (by simp [a,c]) l
    ((List.nodup_finRange n).map (show Function.Injective g by intros i j e; simpa [g] using e))
    (by simp [a,l,g]) (by simp [c,l,g])
  rw [sz] at h size pos
  have k := rigid_hits D b d h large pos (by simp [b,a,c,l,g]) (by simp [d,a,c,l,g])
    (by simp [b,d]) (by intros i j e; simpa [b] using e)
  refine ⟨Q ⊕ Bool,inferInstance,closeAt D b d,?_,k,?_,
    not_boolean _ n (fun m => (k m).imp fun _ x => x.1)⟩
  · rw [Nat.card_sum,bool_size,size]
  intro basis
  cases n with
  | zero => omega
  | succ m => exact first_hit_positive D b d (by simp [b,d]) basis m (pos basis)

end Alt
end Free
end Covering
