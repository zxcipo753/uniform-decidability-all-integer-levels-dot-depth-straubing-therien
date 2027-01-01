module

public import Covering.GridInsertion

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Dictionary

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis)

theorem same_sorts (M : Type) [Monoid M] [Finite M] {w c v d} (n : ℕ)
    (h : agrees n w v) (g : agrees n c d) : sorts M w c n = sorts M v d n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sorts,sorts,ih (fun i hi => h i (by omega)) (fun i hi => g i (by omega)),h n (by omega),g n (by omega)]

theorem enough_next (n : ℕ) (w c : Sizes) (ok : sufficient M w c n) (K : ℕ) :
    ∃ v d, agrees n w v ∧ agrees n c d ∧ v n=K ∧ sufficient M v d (n+1) := by
  let v (i : ℕ) := if i=n then K else w i
  let d (i : ℕ) := if i=n then Nat.card (D (sorts M w c n) K) else c i
  have h : agrees n w v := fun i hi => (ite_eq_right hi.ne).symm
  have g : agrees n c d := fun i hi => (ite_eq_right hi.ne).symm
  refine ⟨v,d,h,g,ite_eq_left rfl,?_⟩
  intro i hi
  unfold Piece
  rw [← same_sorts M i (w := w) (c := c)
    (fun j hj => h j (by omega)) (fun j hj => g j (by omega))]
  by_cases e : i=n
  · subst i
    simp only [v,d,ite_true,le_refl]
  rw [← h _ (by omega),← g _ (by omega)]
  exact ok i (by omega)

theorem finish_grid (l n : ℕ) (w c : Sizes) (ok : sufficient M w c (n+1)) :
    ∃ v d, agrees (n+1) w v ∧ agrees (n+1) c d ∧ sufficient M v d (n+1+l) ∧
      (∀ i, n+1 ≤ i → i < n+1+l → 0 < v i) ∧
      ∀ i j, n ≤ i → i+2+j=n+1+l → passes I b i j v d := by
  induction l generalizing n w c with
  | zero =>
    exact ⟨w,c,fun _ _ => rfl,fun _ _ => rfl,ok,by intros; omega,by intros; omega⟩
  | succ l ih =>
    obtain ⟨K,_,_,_,bound⟩ := uniform_width I b n l w c ok
    obtain ⟨u,e,p,q,k,m⟩ := enough_next _ _ _ ok (K+1)
    obtain ⟨v,d,f,g,h,big,all⟩ := ih (n+1) u e m
    have a : agrees (n+1) w v := fun i hi => (p _ hi).trans (f _ (by omega))
    have z : agrees (n+1) c d := fun i hi => (q _ hi).trans (g _ (by omega))
    have size : v (n+1)=K+1 := (f _ (by omega)).symm.trans k
    rw [show n+1+(l+1)=n+2+l by omega]
    refine ⟨v,d,a,z,h,?_,?_⟩
    · intro i hi il
      rcases hi.eq_or_lt with rfl|lt
      · omega
      exact big _ lt il
    intro i j ni eq
    rcases ni.eq_or_lt with rfl|lt
    · obtain rfl : j=l := by omega
      exact bound v d a z (by omega) h
    exact all i j lt eq

theorem one_grid (l : ℕ) :
    ∃ w c, w 0=1 ∧ (∀ i < l+1, 0 < w i) ∧ sufficient M w c (l+1) ∧
      ∀ n j, n+2+j=l+1 → passes I b n j w c := by
  obtain ⟨v,d,_,_,e,ok⟩ := enough_next (M := M) 0 (cap 1) (cap 0) (by intro i h; omega) 1
  obtain ⟨w,c,p,_,h,pos,pass⟩ := finish_grid I b l 0 v d ok
  have k := (p 0 (by decide)).symm.trans e
  rw [show 0+1+l=l+1 by omega] at h pos pass
  refine ⟨w,c,k,?_,h,fun n j => pass n j (Nat.zero_le _)⟩
  intro i hi
  by_cases z : i=0
  · rw [z,k]; decide
  exact pos i (by omega) hi

end Grid
end Covering
