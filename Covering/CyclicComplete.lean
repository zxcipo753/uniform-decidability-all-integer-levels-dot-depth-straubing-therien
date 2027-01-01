module

public import Covering.CyclicOrder

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) {n k l : ℕ} {w c : Sizes} {x : Word A}

theorem positive_seed (grid : validGrid I b w c (k+1+l))
    (a : C M w c (k+1+l)) (h : seed I b w c (k+1+l) 0 x a)
    (prev : previousRows I b w c (k+1+l) (row w c (k+1+l) a))
    (pos : 0 < (row w c (k+1+l) a).g k)
    (low : ∀ i, k+1 ≤ i → i < k+1+l → (row w c (k+1+l) a).g i = 0) :
    ready I b w c (k+1+l) (row w c (k+1+l) a) := by
  have ha : (eval I b w c (k+1+l) 0).holds x a := gen_base h
  have cutH := cut_seed I b x (k+1) l 0 a h low
  rw [Nat.zero_add] at cutH
  let z := cut (k+1) l a
  let U := eval I b w c k (l+1)
  let g := z.tag.1
  have st : seeds (U.F g) (piAt I b w c k l) z.tag.2.val x (z.data.1,z.data.2) := cutH
  rw [(cut_top (k+1) l a).2.1 k (by omega),row_g] at pos
  have p : 0 < z.tag.2.val := pos
  let i : Fin (c k+1) := ⟨z.tag.2.val-1,lt_of_le_of_lt (Nat.sub_le _ _) z.tag.2.isLt⟩
  have e : z.tag.2.val=i.val+1 := (Nat.sub_add_cancel p).symm
  have small : i.val < z.tag.2.val := by omega
  rw [e,seeds_succ] at st
  rcases st with old|⟨hx,u,d,t,hu,hd,up,sub⟩
  · let q : C M w c (k+1) := ⟨(g,i),z.data⟩
    have hq : (eval I b w c (k+1) l).holds x q :=
      (U.step_iff _ (all_laws b l) g i x z.data.1 z.data.2).mpr old
    exact use_old I b grid a ha prev q hq z rfl rfl small le_rfl (.inl le_rfl)
  let q : C M w c (k+1) := ⟨(g,i),(u,d)⟩
  have hq : (eval I b w c (k+1) l).holds x q :=
    (U.step_iff _ (all_laws b l) g i x u d).mpr t
  exact use_old I b grid a ha prev q hq z rfl rfl small up (.inr ⟨hx,Prod.ext hu hd,sub⟩)

theorem ready_seed (grid : validGrid I b w c n)
    (a : C M w c n) (h : seed I b w c n 0 x a)
    (prev : previousRows I b w c n (row w c n a)) : ready I b w c n (row w c n a) := by
  let f := (row w c n a).g
  let s := (Finset.range n).filter fun i => 0 < f i
  by_cases non : s.Nonempty
  · let k := s.max' non
    have m := Finset.mem_filter.mp (s.max'_mem non)
    have kn : k < n := Finset.mem_range.mp m.1
    have pos : 0 < (row w c n a).g k := m.2
    have low : ∀ i, k+1 ≤ i → i < n → (row w c n a).g i=0 := by
      intro i hi hn
      by_contra e
      have le : i ≤ k := Finset.le_max' s i (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hn,Nat.pos_of_ne_zero e⟩)
      omega
    obtain ⟨l,eq⟩ := Nat.exists_eq_add_of_le kn
    have key : ∀ j, k+1+j=n → ready I b w c n (row w c n a) := by
      intro j hj
      clear_value k
      clear eq m non s f
      subst n
      exact positive_seed I b grid a h prev pos low
    exact key l (by omega)
  have z : ∀ i, 0 ≤ i → i < n → (row w c n a).g i=0 := by
    intro i _ hi
    by_contra e
    exact non ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Nat.pos_of_ne_zero e⟩⟩
  have atom : Covering.atom (words A) x := by
    have aux (m) (d : C M w c (0+m)) (hd : seed I b w c (0+m) 0 x d)
        (z : ∀ i, 0 ≤ i → i < 0+m → (row w c (0+m) d).g i=0) :
        Covering.atom (words A) x := (cut_seed I b x 0 m 0 d hd z).1
    have q := aux n
    rw [Nat.zero_add] at q
    exact q a h z
  intro p hp
  have ha : (eval I b w c n 0).holds x a := gen_base h
  exact ⟨_,append_rule I b hp _ (fun T inc => ⟨⟨a,rfl⟩,.atom (atom_rule I b inc grid.1 a ha atom)⟩),
    fun _ m => List.mem_append_left _ m,List.mem_append_right _ List.mem_cons_self⟩

def gradesOf (n : ℕ) (r : Row M) := toLex (fun i : Fin n => r.g i.val)

theorem ready_row (grid : validGrid I b w c n) (a : C M w c n)
    (h : (eval I b w c n 0).holds x a) : ready I b w c n (row w c n a) := by
  suffices ∀ g : Lex (Fin n → ℕ), ∀ d : C M w c n, ∀ y,
      (eval I b w c n 0).holds y d → gradesOf n (row w c n d)=g →
      ready I b w c n (row w c n d) from this _ a x h rfl
  intro g
  have wf : WellFounded ((· < ·) : Lex (Fin n → ℕ) → _ → Prop) := wellFounded_lt
  induction g using WellFounded.induction wf with
  | h g ih =>
    intro d y hy eq
    let f := fun z => row w c n (⟨d.tag,z⟩ : C M w c n)
    let R := fun (_ : Word A) z => ready I b w c n (f z)
    have ct : ClosedTable R := by
      constructor
      · intro z
        by_cases ok : ready I b w c n (f z) <;> simp [R,ok]
      · intro _ _ u v hu hv
        exact add_product I b (t := f (u*v)) (w := w) (c := c) (n := n) ⟨⟨d.tag,u*v⟩,rfl⟩ hu hv (row_agree (a := ⟨d.tag,u⟩) (d := ⟨d.tag,u*v⟩) rfl)
          (row_agree (a := ⟨d.tag,v⟩) (d := ⟨d.tag,u*v⟩) rfl)
          (row_factor ⟨d.tag,u*v⟩ ⟨d.tag,u⟩ ⟨d.tag,v⟩ ⟨rfl,rfl,le_rfl⟩)
      intro _ u v hu le
      have sub := row_sub (a := (⟨d.tag,v⟩ : C M w c n)) (d := ⟨d.tag,u⟩) le
      exact add_one I b hu fun _ m _ _ => ⟨⟨⟨d.tag,v⟩,rfl⟩,.weaken m sub.1
        (.inl (row_agree (a := ⟨d.tag,u⟩) (d := ⟨d.tag,v⟩) rfl)) sub.2⟩
    apply hy R ct
    intro z u hu
    apply ready_seed I b grid ⟨d.tag,u⟩ (x := z) hu
    intro e y he i hi up
    have same := row_agree (a := (⟨d.tag,u⟩ : C M w c n)) (d := d) rfl
    have lt : gradesOf n (row w c n e) < g := by
      rw [← eq]
      exact ⟨⟨i,hi⟩,fun j hj => (up.1 _ hj).trans (same _ j.isLt),
        up.2.trans_eq (same _ hi)⟩
    exact ih _ lt e y he rfl

end
end Cyclic
end Covering
