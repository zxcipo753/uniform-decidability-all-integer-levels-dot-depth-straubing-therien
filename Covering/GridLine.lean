module

public import Covering.GridSingle

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Free.Alt Classes Representatives

variable {X Y : Type}

def line (f : ℕ → Y) (k : ℕ) : ℕ → Tree Y
  | 0 => .node (f k) []
  | n+1 => .node (f k) [line f (k+1) n]

theorem line_size (f : ℕ → Y) (k l) : vertices (line f k l)=l+1 := by
  induction l generalizing k with
  | zero => simp [line,vertices_node]
  | succ l ih => simp [line,vertices_node,ih]; omega

theorem line_map (f : ℕ → Y) (g : ℕ → X) (r : Y → X → Prop) (k l)
    (h : ∀ i, r (f i) (g i)) : Weak r (line f k l) (line g k l) := by
  induction l generalizing k with
  | zero => exact .hit (h k) (by simp)
  | succ l ih =>
    refine .hit (h k) ?_
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact .skip List.mem_cons_self (ih _)

theorem line_order [PartialOrder X] (g : ℕ → X) (k l : ℕ)
    (h : ∀ i, k ≤ i → i < k+l → g i ≤ g (i+1)) :
    (original X).above (g k) (line g k l) := by
  induction l generalizing k with
  | zero => rw [line,Frame.above]; exact ⟨_,le_rfl,rfl,by simp⟩
  | succ l ih =>
    rw [line,Frame.above]
    refine ⟨_,le_rfl,rfl,?_⟩
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact (original X).down (h _ le_rfl (by omega))
      (ih _ (fun i hi hk => h i (by omega) (by omega)))

theorem line_bound [PartialOrder X] (p : Y → X → Prop) (f : ℕ → Y)
    (x : X) (m : ℕ)
    (no : ∀ z, x ≤ z → ∀ i < m, p (f i) z → p (f (i+1)) z → False)
    {t u} (e : Weak p t u) (k l) (sz : k+l ≤ m) (eq : t=line f k l)
    (h : (original X).above x u) :
    l+1 ≤ vertices u ∧ (vertices u=l+1 → p (f k) u.root) := by
  induction e generalizing k l with
  | @hit a z s v root _ ih =>
    rw [Frame.above] at h
    obtain ⟨y,hx,g,hv⟩ := h
    obtain rfl : y=z := g
    have atY : (original X).above x (.node y v) := by
      rw [Frame.above]; exact ⟨_,hx,rfl,hv⟩
    cases l with
    | zero =>
      rw [line] at eq
      cases eq
      exact ⟨by rw [vertices_node]; omega,fun _ => root⟩
    | succ l =>
      rw [line] at eq
      cases eq
      obtain ⟨bound,tight⟩ := ih _ List.mem_cons_self (k+1) l (by omega) rfl atY
      have neq : vertices (.node y v) ≠ l+1 :=
        fun e => no y hx k (by omega) root (tight e)
      exact ⟨by omega,fun _ => root⟩
  | @skip z v t u hu _ ih =>
    rw [Frame.above] at h
    obtain ⟨y,hx,_,hy⟩ := h
    have low := (ih k l sz eq ((original X).down hx (hy _ hu))).1
    have high := part_le hu
    rw [vertices_node]
    unfold mass at high
    exact ⟨by omega,by intro; omega⟩

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (w c : Sizes) (j : ℕ)
local notation "T" => positive b A j

noncomputable def series (f : ℕ → Word A) (i : ℕ) := bare (I.μ (f i))

theorem line_fits (ok : sufficient M w c 1) (f : ℕ → Word A)
    (k l : ℕ) (sz : l+1 ≤ w 1)
    (cmp : ∀ i < k+l, (T).compare.rel (f i) (f (i+1)))
    (h : (T).compare.rel (f 0) (f k)) :
    branch I b w c 1 j (f 0) (line (series I f) k l) := by
  let g (i) := point (T) (f i)
  rw [branch_classes I b w c 1 j ok]
  refine ⟨line g k l,by rwa [line_size],(original _).down ((order (T) _ _).mpr h)
    (line_order g k l fun i _ e => (order (T) _ _).mpr (cmp _ e)),line_map _ g _ _ _ ?_⟩
  intro i
  exact ⟨f i,rfl,gradeZero I w c (f i),grade_zero_true I b w c _ _,bare_serves I w c _⟩

theorem line_forced (ok : sufficient M w c 1) (f : ℕ → Word A)
    (m : ℕ) (v : Word A) (h : (T).compare.rel (f 0) v)
    (conflict : ∀ x y, (T).compare.rel (f 0) x → (T).compare.Same x y →
      ∀ i < m, I.μ x=I.μ (f i) → I.μ y=I.μ (f (i+1)) → False)
    (k : branch I b w c 1 j v (line (series I f) 0 m)) : m+1 ≤ w 1 := by
  obtain ⟨u,sz,hv,p⟩ := (branch_classes I b w c 1 j ok v _).mp k
  have no (z) (hz : point (T) (f 0) ≤ z) (i) (hi : i < m)
      (a : atVertex I b w c 1 j (series I f i) z)
      (e : atVertex I b w c 1 j (series I f (i+1)) z) : False := by
    obtain ⟨x,rfl,kx⟩ := a
    obtain ⟨y,g,ky⟩ := e
    exact conflict x y ((order (T) _ _).mp hz) ((Classes.eq (T) _ _).mp g.symm)
      i hi (bare_label I b w c _ _ _ kx) (bare_label I b w c _ _ _ ky)
  exact (line_bound _ _ _ m no p 0 m (by omega) rfl
    ((original _).down ((order (T) _ _).mpr h) hv)).1.trans sz

end Grid
end Covering
