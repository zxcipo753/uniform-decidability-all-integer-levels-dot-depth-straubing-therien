module

public import Covering.CyclicAtom

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) {n l : ℕ} {w c : Sizes}
  (x : Word A) {T : List (Row M)}

abbrev full (n : ℕ) (a : C M w c n) (l j : ℕ) :=
  Grid.extend I b n w c x a l j

theorem full_idem (hx : x*x=x) (a : C M w c n) (ha : a.data*a.data=a.data) (l j) :
    (full I b x n a l j).data * (full I b x n a l j).data = (full I b x n a l j).data := by
  induction l generalizing j with
  | zero => exact ha
  | succ l ih =>
    refine Prod.ext (ih (j+1)) ?_
    exact (all_profiles I b w c (n+l) j x x).symm.trans (congrArg (piAt I b w c (n+l) j) hx)

theorem full_top (a : C M w c n) (l j) :
    let s := row w c (n+l) (full I b x n a l j)
    let r := row w c n a
    s.m=r.m ∧ agree s r n ∧ ∀ i < n, s.L i=r.L i := by
  induction l generalizing j with
  | zero => exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ l ih =>
    have m := ih (j+1)
    exact ⟨m.1,fun i hi => (row_prev (n := n+l) (full I b x n a (l+1) j)
      (show i < n+l by omega)).1.trans (m.2.1 i hi),fun i hi =>
      (row_prev (n := n+l) (full I b x n a (l+1) j)
        (show i < n+l by omega)).2.trans (m.2.2 i hi)⟩

theorem full_includes (a : C M w c n) (l j)
    (s : C M w c (n+l)) (h : (eval I b w c (n+l) j).holds x s) :
    ∀ i, n ≤ i → i < n+l →
      (row w c (n+l) s).L i ⊆ (row w c (n+l) (full I b x n a l j)).L i := by
  induction l generalizing j with
  | zero => intros; omega
  | succ l ih =>
    have q := (eval I b w c (n+l) (j+1)).project_step _ (all_laws b j)
      s.tag.1 s.tag.2 x s.data.1 s.data.2 h
    intro i hi lt
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with k|rfl
    · erw [(row_prev s k).2,(row_prev (full I b x n a (l+1) j) k).2]
      exact ih (j+1) (trim s) q.1 i hi k
    erw [row_l (n := n+l) s,row_l (n := n+l) (full I b x n a (l+1) j)]
    exact fun _ m => allowed_mono q.2 m

def cut (n : ℕ) : (l : ℕ) → C M w c (n+l) → C M w c n
  | 0,a => a
  | l+1,a => cut n l (trim a)

theorem cut_top (n l) (a : C M w c (n+l)) :
    let s := row w c (n+l) a
    let r := row w c n (cut n l a)
    s.m=r.m ∧ agree s r n ∧ ∀ i < n, s.L i=r.L i := by
  induction l with
  | zero => exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | succ l ih =>
    have m := ih (trim a)
    exact ⟨m.1,fun i hi => (row_prev (n := n+l) a (show i < n+l by omega)).1.trans
      (m.2.1 i hi),fun i hi => (row_prev (n := n+l) a (show i < n+l by omega)).2.trans
      (m.2.2 i hi)⟩

def seed (I : Input A M) (b : Basis) (w c : Sizes) (n j : ℕ) (x : Word A)
    (a : C M w c n) := (eval I b w c n j).F a.tag x a.data

theorem cut_seed (n l j) (a : C M w c (n+l)) (h : seed I b w c (n+l) j x a)
    (zero : ∀ i, n ≤ i → i < n+l → (row w c (n+l) a).g i=0) :
    seed I b w c n (j+l) x (cut n l a) := by
  induction l generalizing j with
  | zero => exact h
  | succ l ih =>
    have z := zero (n+l) (by omega) (by omega)
    erw [row_g (n := n+l) a] at z
    let U := eval I b w c (n+l) (j+1)
    have p : seeds (U.F a.tag.1) (piAt I b w c (n+l) j) a.tag.2.val x (a.data.1,a.data.2) := h
    rw [z,seeds_zero (U.F a.tag.1) _ (fun h k => U.down _ h k)] at p
    rw [show j+(l+1)=j+1+l by omega]
    apply ih (j+1) (trim a) p.1
    intro i hi lt
    erw [← (row_prev a lt).1]
    exact zero i hi (by omega)

def addFull (w c : Sizes) (n j : ℕ) (r : Row M) :=
  push r n (c n) {D | branch I b w c n j x D}

theorem bind_row (a : C M w c n) (l j) :
    row w c (n+(l+1)) (full I b x n a (l+1) j) =
    row w c (n+1+l) (full I b x (n+1)
      ⟨(a.tag,Fin.last _),(a.data,piAt I b w c n (j+l) x)⟩ l j) := by
  induction l generalizing j with
  | zero => rfl
  | succ l ih =>
    rw [show j+(l+1)=j+1+l by omega]
    change addFull I b x w c (n+(l+1)) j (row w c _ (full I b x n a (l+1) (j+1))) =
      addFull I b x w c (n+1+l) j (row w c _ (full I b x (n+1)
        ⟨(a.tag,Fin.last _),(a.data,piAt I b w c n (j+1+l) x)⟩ l (j+1)))
    rw [ih,show n+(l+1)=n+1+l by omega]

theorem upper_test {k} (inc : includesGrid I b w c (k+2+l) T)
    (side : passes I b k l w c) (a : C M w c (k+1))
    (ha : (eval I b w c (k+1) (l+1)).holds x a) :
    upper T k l (row w c (k+1+(l+1)) (full I b x (k+1) a (l+1) 0))
      {D | branch I b w c k (l+1) x D} := by
  intro D hD R hR
  have e : row w c (k+1+(l+1)) (full I b x (k+1) a (l+1) 0) =
      row w c (k+2+l) (oldRow I b k l w c x a) := by
    have p := bind_row I b x a l 0
    rw [Nat.zero_add] at p
    exact p
  rw [e] at hR
  have sup := (read_iff _ _ _).mp hR
  obtain ⟨y,Q,h,g⟩ := side x a ha D R hD sup
  exact ⟨Q,moved_join h,list_support I b inc g⟩

end
end Cyclic
end Covering
