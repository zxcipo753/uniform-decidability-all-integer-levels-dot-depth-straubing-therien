module

public import Covering.GridCenters

@[expose] public section
open Set Topology
namespace Covering
namespace Grid
open Free Classes Representatives

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (n : ℕ)

/-- At the l indices below the retained edge, transfer each branch within
its own completion. The number j is the offset below these l indices. -/
def carry (x y : Word A) : ℕ → ℕ → Prop
  | 0, _ => True
  | l+1, j => carry x y l (j+1) ∧
      ∀ w c, sufficient M w c (n+l) → ∀ r, branch I b w c (n+l) j x r →
        ∃ s, Sync (safe (n+l)) s r ∧ branch I b w c (n+l) j y s

theorem carry_near (l j) (y : Word A) :
    ∃ V : Set (Word A), IsOpen V ∧ y ∈ V ∧ ∀ x ∈ V, carry I b n x y l j := by
  induction l generalizing j with
  | zero => exact ⟨univ,isOpen_univ,mem_univ _,fun _ _ => trivial⟩
  | succ l ih =>
    obtain ⟨U,op,hy,d⟩ := ih (j+1)
    obtain ⟨V,N,o,k,e⟩ := branch_transfer I b (n+l) j 0 0
      (safe_transfer I b (n+l) (j+1) 0 (Nat.zero_le _) 0) y
    refine ⟨U ∩ V,op.inter o,⟨hy,k⟩,?_⟩
    intro x hx
    rw [carry]
    refine ⟨d x hx.1,?_⟩
    intro w c ok r h
    have lim : everywhere (limited 0 0 (n+l)) r :=
      (all_quant (p := fun i : Fin 0 => atMost i.val 0 (n+l)) _).mp (fun i => Fin.elim0 i)
    obtain ⟨s,sy,_,g⟩ := e x hx.2 w c ok r lim h
    exact ⟨s,sync_mono (fun _ _ z => z.1) sy,g⟩

theorem below_same {x y : Word A} {i j} (le : j ≤ i)
    (h : (positive b A i).compare.Same x y) : (positive b A j).compare.Same x y := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih (previous h.1)

theorem carry_same (l j) {x y z : Word A} (e : point (positive b A (j+l)) y =
    point (positive b A (j+l)) z) (m : carry I b n x y l j) : carry I b n x z l j := by
  induction l generalizing j with
  | zero => trivial
  | succ l ih =>
    rw [carry] at m ⊢
    refine ⟨ih (j+1) (by rw [show j+1+l=j+(l+1) by omega]; exact e) m.1,?_⟩
    intro w c ok r h
    obtain ⟨s,u,v⟩ := m.2 w c ok r h
    refine ⟨s,u,?_⟩
    have f := (Classes.eq (positive b A j) y z).mpr
      (below_same b (Nat.le_add_right _ _) ((Classes.eq _ y z).mp e))
    rw [branch_classes I b w c (n+l) j ok] at v ⊢
    rwa [← f]

theorem lower_neighborhoods (l : ℕ) :
    ∃ O : Space (positive b A l) → Set (Space (positive b A l)),
      (∀ z, O z ∈ 𝓝 z) ∧
      ∀ x y, point (positive b A l) x ∈ O (point (positive b A l) y) → carry I b n x y l 0 := by
  let R (x y : Word A) (_ : ℕ) := carry I b n x y l 0
  have near (y) : ∃ (V : Set (Word A)) (k : ℕ), IsOpen V ∧ y ∈ V ∧ ∀ x ∈ V, R x y k := by
    obtain ⟨V,u⟩ := carry_near I b n l 0 y
    exact ⟨V,0,u⟩
  choose O N nh d using Classes.uniform (positive b A l) R (fun _ _ _ _ _ h => h) near
  refine ⟨O,nh,?_⟩
  intro x y h
  obtain ⟨z,e,k⟩ := d _ x h
  exact carry_same I b n l 0 (by rw [Nat.zero_add]; exact e) k

variable (w c : Sizes)

/-- Extend a specified true upper color by the full profiles at their caps. -/
noncomputable def extend (x : Word A) (a : Col (sorts M w c n)) :
    (l j : ℕ) → Col (sorts M w c (n+l))
  | 0, _ => a
  | l+1, j =>
    let d := extend x a l (j+1)
    ⟨(d.tag,Fin.last _),(d.data,piAt I b w c (n+l) j x)⟩

theorem extend_true (x) (a : Col (sorts M w c n)) (l j)
    (ok : sufficient M w c (n+l)) (h : (eval I b w c n (j+l)).holds x a) :
    (eval I b w c (n+l) j).holds x (extend I b n w c x a l j) := by
  induction l generalizing j with
  | zero => exact h
  | succ l ih =>
    have eq : j+1+l=j+(l+1) := by omega
    have m := ih (j+1) (previous_grid ok) (by rw [eq]; exact h)
    exact all_attachments I b w c (n+l) j x _ m (Fin.last _) (ok _ (Nat.lt_succ_self _))

/-- The old and new restrictions through the current index are related by
the prescribed join J. Peel one moved forest at each lower index. -/
def moved (J : Req M n → Req M n → Prop) :
    (l : ℕ) → Req M (n+l) → Req M (n+l) → Prop
  | 0, a, b => J a b
  | l+1, a, b => moved J l a.2.root b.2.root ∧
      List.Forall₂ (Sync (safe (n+l))) a.2.kids b.2.kids

theorem synced_list {X : Type} (p : X → X → Prop) (l : List (Tree X × Tree X))
    (h : ∀ i ∈ l, Sync p i.1 i.2) :
    List.Forall₂ (Sync p) (l.map Prod.fst) (l.map Prod.snd) := by
  induction l with
  | nil => exact .nil
  | cons i l ih =>
    exact .cons (h i List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

theorem reattach (x y) (a : Col (sorts M w c n)) (l j)
    (ok : sufficient M w c (n+l)) (tr : carry I b n x y l j)
    (J : Req M n → Req M n → Prop)
    (base : ∀ r, serves w c n a r → ∃ s, J s r ∧ supported I b w c n (j+l) y s)
    (r) (h : serves w c (n+l) (extend I b n w c x a l j) r) :
    ∃ s, moved n J l s r ∧ supported I b w c (n+l) j y s := by
  induction l generalizing j with
  | zero => exact base r h
  | succ l ih =>
    rw [carry] at tr
    have prev := previous_grid ok
    have eq : j+1+l=j+(l+1) := by omega
    erw [serves] at h
    obtain ⟨u,g,z⟩ := ih (j+1) prev tr.1 (by rw [eq]; exact base) _ h.2.1
    obtain ⟨k,e,info⟩ := select_children r.2.kids (fun v t => Sync (safe (n+l)) v t ∧
      branch I b w c (n+l) j y v) (fun t ht => tr.2 w c prev t (h.2.2 _ ht))
    have kids : ∀ v ∈ k.map Prod.fst, branch I b w c (n+l) j y v := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hv
      exact (info i hi).2
    have atCap := stack I b (n+l) j y w c u _ z kids (Fin.last _) (ok _ (Nat.lt_succ_self _))
    refine ⟨linked (c (n+l)) u (k.map Prod.fst),⟨g,?_⟩,atCap⟩
    rw [← e]
    exact synced_list _ k (fun i hi => (info i hi).1)

end Grid
end Covering
