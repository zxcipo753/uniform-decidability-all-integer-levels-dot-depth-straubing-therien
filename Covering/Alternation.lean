module

public import Covering.AllPowers
public import Mathlib.Data.Fintype.Sum

@[expose] public section
open Set Filter Topology Sum
namespace Covering
namespace Free
namespace Alt

variable {A Q R : Type} [Finite A] [Finite Q] [Finite R]

omit [Finite A] in
theorem extend_run (D : DFA A Q) :
    ∃ f : Word A → Q → Q, (∀ l, f (word l) = fun q => D.evalFrom q l) ∧
      (∀ x y, f (x*y) = (f y) ∘ (f x)) ∧ ∀ g, IsClopen {x | f x=g} :=
  extend (fun l q => D.evalFrom q l) (fun x y => y ∘ x)
    (fun x y => funext fun q => D.evalFrom_of_append q x y)

noncomputable def run (D : DFA A Q) := (extend_run D).choose

omit [Finite A] in
theorem finite_run (D : DFA A Q) (l : List A) (q) : run D (word l) q = D.evalFrom q l :=
  congrFun ((extend_run D).choose_spec.1 l) q

omit [Finite A] in
theorem letter_run (D : DFA A Q) (a : A) (q) : run D (word [a]) q = D.step q a :=
  finite_run D [a] q

omit [Finite A] in
theorem run_mul (D : DFA A Q) (x y : Word A) (q) :
    run D (x*y) q = run D y (run D x q) :=
  congrFun ((extend_run D).choose_spec.2.1 x y) q

noncomputable def mask (x : Word A) := Input.alphabet.alph x

theorem mask_mul (x y : Word A) : mask (x*y)=mask x ∪ mask y :=
  Input.alphabet.mul x y

theorem mask_one (a : A) : mask (word [a])={a} := by
  unfold mask
  rw [Input.alphabet.finite]
  ext; simp

theorem simulate (D : DFA A Q) (E : DFA A R) (x : Word A) (f : Q → R)
    (h : ∀ q a, a ∈ mask x → E.step (f q) a = f (D.step q a)) (q) :
    run E x (f q)=f (run D x q) := by
  obtain ⟨l,⟨hd,he⟩,ha⟩ := dense.exists_mem_open
    ((((extend_run D).choose_spec.2.2 (run D x)).isOpen.inter
      ((extend_run E).choose_spec.2.2 (run E x)).isOpen).inter
      (Input.alphabet.fiber (mask x)).isOpen) ⟨x,⟨rfl,rfl⟩,rfl⟩
  change run D (word l)=run D x at hd
  change run E (word l)=run E x at he
  change Input.alphabet.alph (word l)=mask x at ha
  rw [Input.alphabet.finite] at ha
  rw [← hd,← he,finite_run,finite_run]
  have sub : ∀ i ∈ l, i ∈ mask x := fun _ hi => ha ▸ hi
  clear ha hd he
  induction l generalizing q with
  | nil => rfl
  | cons i t ih =>
    rw [DFA.evalFrom_cons,DFA.evalFrom_cons,h q i (sub _ List.mem_cons_self)]
    exact ih _ (fun a k => sub a (List.mem_cons_of_mem _ k))

theorem fixed (D : DFA A Q) (x : Word A) (q)
    (h : ∀ a ∈ mask x, D.step q a=q) : run D x q=q :=
  simulate D D x (fun _ => q) (fun _ => h) q

theorem stabilize (D : DFA A Q) {w t : Word A}
    (lim : Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 t))
    {q p} (h : run D w q=p) (k : run D w p=p) :
    run D t q=p ∧ mask t=mask w := by
  have e : ∀ n, run D (w^(n+1)) q=p ∧ mask (w^(n+1))=mask w := by
    intro n
    induction n with
    | zero => simp [h]
    | succ n ih =>
      rw [pow_succ,run_mul,mask_mul,ih.1,ih.2,union_self]
      exact ⟨k,rfl⟩
  obtain ⟨n,hn,ha⟩ := (lim.eventually
    ((((extend_run D).choose_spec.2.2 (run D t)).isOpen.inter
      (Input.alphabet.fiber (mask t)).isOpen).mem_nhds ⟨rfl,rfl⟩)).exists
  change run D (w^n.factorial)=run D t at hn
  change mask (w^n.factorial)=mask t at ha
  have eq := e (n.factorial-1)
  rw [Nat.sub_add_cancel (Nat.factorial_pos _),hn,ha] at eq
  exact eq

theorem idem_insert (b : Basis) (n : ℕ) {t v : Word A} (ht : t*t=t)
    (h : (prior b A n).rel v t) : (positive b A n).compare.rel t (t*v*t) := by
  have e (m : ℕ) : t^(m+1)=t := by
    induction m with
    | zero => exact pow_one _
    | succ m ih => rw [pow_succ,ih,ht]
  have lim : Tendsto (fun m : ℕ => t^m.factorial) atTop (𝓝 t) :=
    tendsto_const_nhds.congr' (Eventually.of_forall fun m => by
      have k := e (m.factorial-1)
      rw [Nat.sub_add_cancel (Nat.factorial_pos _)] at k
      exact k.symm)
  simpa only [ht] using all_powers b n lim ht h

def first [DecidableEq A] (a : A) : DFA A Bool where
  start := false
  step q i := if i=a then true else q
  accept := {true}

noncomputable def nextTest [DecidableEq A] (D : DFA A Q) (e : A) : DFA A (Q ⊕ Bool) := by
  classical
  exact {
    start := inr false
    step := fun s a => match s with
      | inr b => if b then inr true else if a=e then inl D.start else inr false
      | inl q => if a=e then (if q ∈ D.accept then inl D.start else inr true)
          else inl (D.step q a)
    accept := {inr true}
  }

theorem bool_size : Nat.card Bool=2 := by rw [Nat.card_eq_fintype_card]; rfl

variable [DecidableEq A]

def Pair (D : DFA A Q) (n : ℕ) (S : Set A) (t z : Word A) :=
  mask t ⊆ S ∧ mask z ⊆ S ∧ run D t D.start ∉ D.accept ∧ run D z D.start ∈ D.accept ∧
    ∀ b, (positive b A n).compare.rel t z

theorem start_pair (a c : A) (ne : c≠a) :
    ∃ t z, Pair (first a) 0 {a,c} t z := by
  let D := first a
  obtain ⟨t,it,lt⟩ := omega_limit (word [c])
  have h (q) : run D (word [c]) q=q := by rw [letter_run]; simp [D,first,ne]
  obtain ⟨ft,mt⟩ := stabilize D lt (h false) (h false)
  have gt := (stabilize D lt (h true) (h true)).1
  rw [mask_one] at mt
  refine ⟨t,t*word [a]*t,?_,?_,?_,?_,?_⟩
  · rw [mt]; simp
  · rw [mask_mul,mask_mul,mt,mask_one]; simp
  · change run D t false ≠ true
    simp [ft]
  · change run D (t*word [a]*t) false = true
    rw [run_mul,run_mul,ft,letter_run]
    simpa [D,first] using gt
  intro b
  apply idem_insert b 0 it
  cases b with
  | st =>
    change (ST A).compare.rel _ _
    rintro _ (rfl|rfl) h'
    · contradiction
    exact mem_univ _
  | dd =>
    change (DD A).compare.rel _ _
    rintro _ (rfl|rfl|rfl|rfl) h'
    · contradiction
    · have k := congrArg mask (show word [a]=1 from h')
      rw [mask_one,show mask (1 : Word A)=∅ from Input.alphabet.alph_one] at k
      simp at k
    · intro k
      rw [show t=1 from k,show mask (1 : Word A)=∅ from Input.alphabet.alph_one] at mt
      simp at mt
    exact mem_univ _

theorem step_pair {Q : Type} [Fintype Q] (D : DFA A Q) (e : A) {n S t z} (h : Pair D n S t z) (ne : e ∉ S) :
    ∃ u v, Pair (nextTest D e) (n+1) (insert e S) u v := by
  classical
  obtain ⟨ht,hz,nt,az,le⟩ := h
  let E := nextTest D e
  let w := z*word [e]
  let s : Q ⊕ Bool := inl D.start
  have sim (x : Word A) (hx : mask x ⊆ S) (q) :
      run E x (inl q) = inl (run D x q) := by
    apply simulate D E x inl _ q
    intro q a ha
    have k : a ≠ e := fun k => ne (k ▸ hx ha)
    simp [E,nextTest,k]
  have idle : run E z (inr false)=inr false := by
    apply fixed
    intro a ha
    have k : a ≠ e := fun k => ne (k ▸ hz ha)
    simp [E,nextTest,k]
  have ok (x : Word A) : run E x (inr true)=inr true :=
    fixed E x _ (by intros; simp [E,nextTest])
  have enter : run E w E.start=s := by
    change run E (z*word [e]) (inr false)=s
    rw [run_mul,idle,letter_run]
    simp [E,nextTest,s]
  have loop : run E w s=s := by
    unfold w s
    rw [run_mul,sim z hz,letter_run]
    simp [E,nextTest,az]
  obtain ⟨u,iu,lu⟩ := omega_limit w
  obtain ⟨r,_,inv,_⟩ := omega_inverse lu
  obtain ⟨start,m⟩ := stabilize E lu enter loop
  have ms : mask w ⊆ insert e S := by
    rw [show w=z*word [e] from rfl,mask_mul,mask_one]
    exact union_subset (hz.trans (subset_insert _ _)) (singleton_subset_iff.mpr (mem_insert _ _))
  have rs : mask r ⊆ insert e S := by
    have eq := congrArg mask inv
    rw [mask_mul,m] at eq
    exact fun _ k => ms (eq ▸ (show _ ∈ mask r ∪ mask w from Or.inl k))
  let y := r*u
  have yinv : y*w=u := by
    have comm := (omega_inverse lu).choose_spec.2.2
    unfold y
    rw [mul_assoc,← comm,← mul_assoc,inv,iu]
  have back : run E y s=s ∨ run E y s=inr true := by
    unfold y
    rw [show u=r*w from inv.symm,show w=z*word [e] from rfl,run_mul,run_mul,run_mul,letter_run]
    cases run E z _ with
    | inl q => by_cases g : q ∈ D.accept <;> simp [E,nextTest,s,g]
    | inr b => cases b <;> simp [E,nextTest,s]
  let V := y*(t*word [e])
  refine ⟨u,u*V*u,?_,?_,?_,?_,?_⟩
  · rw [m]; exact ms
  · unfold V y
    simp only [mask_mul,mask_one,union_subset_iff]
    have sub : mask u ⊆ insert e S := by rw [m]; exact ms
    exact ⟨⟨sub,⟨⟨rs,sub⟩,ht.trans (subset_insert _ _),singleton_subset_iff.mpr (mem_insert _ _)⟩⟩,sub⟩
  · rw [start]
    simp [s,nextTest]
  · change run E (u*(y*(t*word [e]))*u) E.start=inr true
    rw [run_mul,run_mul,start,run_mul]
    rcases back with k|k
    · rw [k,run_mul,show s=inl D.start from rfl,sim t ht,letter_run]
      have hit : E.step (inl (run D t D.start)) e=inr true := by simp [E,nextTest,nt]
      rw [hit,ok]
    rw [k,ok,ok]
  intro b
  apply idem_insert b _ iu
  let C := (positive b A n).compare
  have L := all_laws (A := A) b n
  change C.rel V u
  exact yinv ▸ (show C.rel V (y*w) from L.mul (C.refl y) (L.mul (le b) (C.refl _)))

theorem pair_family (a c : A) (ne : c≠a) (l : List A) (dist : l.Nodup)
    (ha : a ∉ l) (hc : c ∉ l) :
    ∃ (Q : Type) (_ : Fintype Q) (D : DFA A Q) (t z : Word A), Nat.card Q=2*(l.length+1) ∧
      Pair D l.length (insert a (insert c {x | x ∈ l})) t z := by
  induction l with
  | nil =>
    obtain ⟨t,z,h⟩ := start_pair a c ne
    exact ⟨Bool,inferInstance,first a,t,z,bool_size,by simpa using h⟩
  | cons e l ih =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at dist ha hc
    obtain ⟨Q,f,D,t,z,sz,h⟩ := ih dist.2 ha.2 hc.2
    obtain ⟨u,v,k⟩ := step_pair D e h (by simp [Ne.symm ha.1,Ne.symm hc.1,dist.1])
    refine ⟨Q ⊕ Bool,inferInstance,nextTest D e,u,v,?_,?_⟩
    · rw [Nat.card_sum,bool_size,sz,List.length_cons]; omega
    have eq : insert a (insert c {x | x ∈ e::l}) =
        insert e (insert a (insert c {x | x ∈ l})) := by ext; simp; tauto
    rw [eq]
    exact k

end Alt
end Free
end Covering
