module

public import Covering.GridPad

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Free.Alt

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (w c : Sizes) (j : ℕ)

noncomputable def oldAt (p : Word A) :=
  oldRow I b 0 j w c p (gradeZero I w c p)

theorem full_idem (x : Word A) (e : x*x=x) (n l) :
    piAt I b w c n l x * piAt I b w c n l x = piAt I b w c n l x :=
  (all_profiles I b w c n l _ _).symm.trans (congrArg (piAt I b w c n l) e)

theorem extend_idem (p : Word A) (e : p*p=p) (n)
    (a : Col (sorts M w c n)) (h : a.data*a.data=a.data) (l t) :
    let r := extend I b n w c p a l t
    r.data*r.data=r.data := by
  induction l generalizing t with
  | zero => exact h
  | succ l ih => exact Prod.ext (ih (t+1)) (full_idem I b w c p e (n+l) t)

theorem old_idem (p : Word A) (e : p*p=p) :
    let r := oldAt I b w c j p
    r.data*r.data=r.data :=
  extend_idem I b w c p e 2 ⟨((gradeZero I w c p).tag,Fin.last _),
    ((gradeZero I w c p).data,piAt I b w c 1 j p)⟩ (Prod.ext (grade_zero_idem I w c p e)
    (full_idem I b w c p e 1 j)) j 0

/-- The new root has grade g. The retained branch is independent of g. -/
def joinTest (f : ℕ → Word A) (m g : ℕ) (s : Req M (2+j)) :=
  moved 2 (joinedRoot 1 (g,middleInput I f)) j s (pad c (oldInput I c f m) j)

theorem no_join (ok : sufficient M w c (2+j)) (f : ℕ → Word A) (m)
    (size : w 1=m+1)
    (conflict : ∀ x y, (positive b A j).compare.rel (f 0) x → (positive b A j).compare.Same x y →
      ∀ i < m+1, I.μ x=I.μ (f i) → I.μ y=I.μ (f (i+1)) → False)
    (v) (h : (positive b A j).compare.rel (f 0) v)
    (g : ℕ) (s) (r : joinTest I c j f m g s) : ¬supported I b w c (2+j) 0 v s := by
  intro z
  obtain ⟨a,hv,k⟩ := (show supported I b w c 2 j v (strip j s) by
    simpa only [Nat.zero_add] using strip_support I b w c v j 0 s z)
  have eq : (strip j s).2 =
      @Tree.node (Req M 1) (g,middleInput I f) [line (series (M := M) I f) 0 (m+1)] :=
    strip_moved c _ _ j s r
  erw [serves,eq] at k
  have p := (eval I b w c 1 (j+1)).project_step _ (all_laws b j)
    a.tag.1 a.tag.2 v a.data.1 a.data.2 hv
  have bound := line_forced I b w c j (fun i hi => ok i (by omega)) f (m+1) v h conflict
    (allowed_mono p.2 (k.2.2 _ List.mem_cons_self))
  omega

theorem complete_grid (M : Type) [Monoid M] [Finite M] (G : ℕ)
    (capOK : Nat.card (D (top M) 1) ≤ G) (m j : ℕ) :
    ∃ w c : Sizes, w 0=1 ∧ c 0=G ∧ w 1=m+1 ∧
      (∀ i < 2+j, 0 < w i) ∧ sufficient M w c (2+j) := by
  have step (l : ℕ) : ∃ w c : Sizes, w 0=1 ∧ c 0=G ∧ w 1=m+1 ∧
      (∀ i < 2+l, 0 < w i) ∧ sufficient M w c (2+l) := by
    induction l with
    | zero =>
      have init : sufficient M (cap 1) (cap G) 1 := by
        intro i hi
        obtain rfl : i=0 := by omega
        exact capOK
      obtain ⟨v,d,h,k,e,g⟩ := enough_next 1 _ _ init (m+1)
      have a : v 0=1 := (h 0 (by decide)).symm
      refine ⟨v,d,a,(k 0 (by decide)).symm,e,?_,g⟩
      intro i hi
      rcases show i=0 ∨ i=1 by omega with rfl|rfl <;> omega
    | succ l ih =>
      obtain ⟨w,c,a,h,e,m1,g⟩ := ih
      obtain ⟨v,d,k,u,t,f⟩ := enough_next _ _ _ g 1
      refine ⟨v,d,(k _ (by omega)).symm.trans a,(u _ (by omega)).symm.trans h,
        (k _ (by omega)).symm.trans e,?_,f⟩
      intro i hi
      by_cases eq : i=2+l
      · subst i; omega
      rw [← k i (by omega)]
      exact m1 i (by omega)
  exact step j

variable {Q : Type} [Fintype Q] (E : DFA A Q)

def family (_ : Option Empty) := E

def masked := Automata.input (Q := fun _ : Option Empty => Q) (family E)

theorem same_run {x y : Word A} (h : (masked E).μ x=(masked E).μ y) : run E x=run E y := by
  have key (p : Word A) : ((masked E).μ p).val.act none=run E p := by
    obtain ⟨l,e,k⟩ := dense.exists_mem_open
      (((masked E).fiber ((masked E).μ p)).isOpen.inter
        (((extend_run E).choose_spec.2.2 (run E p)).isOpen)) ⟨p,rfl,rfl⟩
    change (masked E).μ (word l)=(masked E).μ p at e
    change run E (word l)=run E p at k
    rw [← e,← k,Input.on_word]
    exact funext fun q => (finite_run E l q).symm
  rw [← key x,← key y,h]

theorem clash (f : ℕ → Word A) (m) (h : Chain E j m f)
    (r : rigid E b j (f 0)) (x y : Word A)
    (hx : (positive b A j).compare.rel (f 0) x) (k : (positive b A j).compare.Same x y)
    (i) (hi : i < m) (a : (masked E).μ x=(masked E).μ (f i))
    (e : (masked E).μ y=(masked E).μ (f (i+1))) : False := by
  have eq := r x y hx k
  rw [same_run E a,same_run E e] at eq
  have iff' := h.2 i hi.le
  rw [eq,h.2 _ hi] at iff'
  exact flip i (Bool.eq_iff_iff.mpr iff'.symm)

end Grid
end Covering
