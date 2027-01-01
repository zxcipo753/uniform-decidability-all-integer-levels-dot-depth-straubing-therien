module

public import Covering.Setup
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
open Set Filter Topology
namespace Covering
variable {A M W : Type} [TopologicalSpace W] [Monoid W] [Monoid M]

noncomputable def weight (d h : ℕ) (M : Type) := 3 ^ (d*(H M+1)+h)

theorem weight_pos (d h : ℕ) (M : Type) : 0 < weight d h M := by
  exact Nat.pow_pos (by decide)

theorem weight_lower {h k : ℕ} (d : ℕ) (M : Type) (le : h ≤ k) :
    weight d h M ≤ weight d k M :=
  Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left le _)

theorem weight_drop (d h : ℕ) (M : Type) :
    weight d (H M) M + weight (d+1) h M < weight (d+1) (h+1) M := by
  have le : weight d (H M) M ≤ weight (d+1) h M := by
    unfold weight
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul,one_mul]
    omega
  have e : weight (d+1) (h+1) M = weight (d+1) h M * 3 := by
    unfold weight
    rw [← Nat.add_assoc,pow_succ]
  have := weight_pos (d+1) h M
  omega

theorem self_piece {C : Type} (t : Tree C) : t ∈ t.pieces := by
  cases t
  rw [Tree.pieces]
  exact mem_insert _ _

theorem joined_piece {t u v r : Template (Color M)} (j : Joined Color.product t u v)
    (hr : r ∈ t.pieces) :
    ∃ p q, p ∈ u.pieces ∧ q ∈ v.pieces ∧ Joined Color.product r p q := by
  induction j with
  | node l hn labels kids ih =>
    rw [Tree.pieces] at hr
    rcases hr with rfl|hr
    · exact ⟨_,_,self_piece _,self_piece _,.node l hn labels kids⟩
    obtain ⟨t,ht,h⟩ := mem_iUnion₂.mp hr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    obtain ⟨p,q,hp,hq,j⟩ := ih i hi h
    refine ⟨p,q,?_,?_,j⟩ <;> rw [Tree.pieces] <;> apply mem_insert_of_mem
    · exact mem_iUnion₂.mpr ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,hp⟩
    exact mem_iUnion₂.mpr ⟨_,List.mem_map.mpr ⟨i,hi,rfl⟩,hq⟩

theorem joined_label {t u v : Template (Color M)} (j : Joined Color.product t u v)
    {a : Color M} (ha : a ∈ t.root) :
    ∃ b ∈ u.root, ∃ c ∈ v.root, Color.product a b c := by
  cases j with
  | node _ _ h _ => exact h _ ha

namespace Setting

variable (S : Setting A W M)

def follows (U : Set M) : ℕ → W → Prop
  | 0, _ => True
  | n+1, x => ∀ i ∈ U, ∃ y, S.hi.rel x y ∧ S.μ y=i ∧ follows U n y

def upperGame (E : Families M) (d : ℕ) (x : W) :=
  ∀ U ∈ E.val, S.follows U d x

/-- A response at any reachable template vertex must leave the full
remaining path budget at that vertex for every subsequent branch. -/
def answers (n : ℕ) (t : Template (Color M)) (x : W) : Prop :=
  ∀ u ∈ t.pieces, ∀ a ∈ u.root, ∀ d, weight d a.level.val M ≤ n →
    ∃ y, S.lo.rel x y ∧ S.μ y=a.label ∧ S.upperGame a.upper d y ∧
      answers (n-weight d a.level.val M) u y
termination_by n
decreasing_by
  have := weight_pos d a.level.val M
  omega

def lowerGame (L : Lower M) (n : ℕ) (x : W) := ∀ t ∈ L, S.answers n t x

def servesAll (a : Color M) (L : Lower M) (d n : ℕ) :=
  ∃ x, S.μ x=a.label ∧ S.upperGame a.upper d x ∧ S.lowerGame L n x

theorem follows_mono {U V : Set M} (h : V ⊆ U) {n : ℕ} {x : W}
    (hx : S.follows U n x) : S.follows V n x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih =>
    rw [follows] at hx ⊢
    intro i hi
    obtain ⟨y,hy,he,hr⟩ := hx i (h hi)
    exact ⟨y,hy,he,ih hr⟩

theorem follows_mul {U V : Set M} {n : ℕ} {x y : W} (hx : S.follows U n x)
    (hy : S.follows V n y) : S.follows (setMul U V) n (x*y) := by
  induction n generalizing x y with
  | zero => trivial
  | succ n ih =>
    rw [follows] at hx hy ⊢
    rintro _ ⟨i,hi,j,hj,rfl⟩
    obtain ⟨p,hp,he,hr⟩ := hx i hi
    obtain ⟨q,hq,hf,hs⟩ := hy j hj
    exact ⟨p*q,S.law₂.mul hp hq,by rw [S.mul,he,hf],ih hr hs⟩

theorem upper_mul_game {E F : Families M} {n : ℕ} {x y : W}
    (hx : S.upperGame E n x) (hy : S.upperGame F n y) : S.upperGame (E*F) n (x*y) := by
  rintro U ⟨_,V,hv,T,ht,h⟩
  exact S.follows_mono h (S.follows_mul (hx V hv) (hy T ht))

theorem upper_shrink {E F : Families M} {n : ℕ} {x : W}
    (hx : S.upperGame E n x) (le : F ≤ E) : S.upperGame F n x :=
  fun U hu => hx U (le hu)

theorem answers_at {n : ℕ} {t : Template (Color M)} {x : W} (h : S.answers n t x)
    {a : Color M} (ha : a ∈ t.root) {d : ℕ} (hd : weight d a.level.val M ≤ n) :
    ∃ y, S.lo.rel x y ∧ S.μ y=a.label ∧ S.upperGame a.upper d y ∧
      S.answers (n-weight d a.level.val M) t y := by
  rw [answers] at h
  exact h _ (by cases t; rw [Tree.pieces]; exact mem_insert _ _) _ ha d hd

omit [Monoid M] in
theorem pieces_trans {t u v : Tree (Set (Color M))} (h : u ∈ t.pieces) (k : v ∈ u.pieces) :
    v ∈ t.pieces := by
  revert u
  apply Tree.pieces_induction (P := fun t => ∀ {u}, u ∈ t.pieces → v ∈ u.pieces → v ∈ t.pieces) t
  intro A l _ ih u hu hv
  rw [Tree.pieces] at hu ⊢
  rcases hu with rfl|hu
  · rwa [Tree.pieces] at hv
  obtain ⟨s,hs,hu⟩ := mem_iUnion₂.mp hu
  exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨s,hs,ih s hs hu hv⟩)

theorem answers_sub {t u : Template (Color M)} {n : ℕ} {x : W}
    (h : S.answers n t x) (hu : u ∈ t.pieces) : S.answers n u x := by
  rw [answers] at h ⊢
  exact fun v hv => h v (pieces_trans hu hv)

theorem answers_mul (n : ℕ) {t u v : Template (Color M)} (hj : Joined Color.product t u v)
    {x y : W} (hx : S.answers n u x) (hy : S.answers n v y) :
    S.answers n t (x*y) := by
  induction n using Nat.strong_induction_on generalizing t u v x y with
  | h n ih =>
    rw [answers]
    intro r hr a ha d hd
    obtain ⟨p,q,hp,hq,j⟩ := joined_piece hj hr
    obtain ⟨b,hb,c,hc,hl,hi,hk,he⟩ := joined_label j ha
    obtain ⟨i,hi',ei,ui,li⟩ := S.answers_at (S.answers_sub hx hp) hb (d := d) (by rwa [← hi])
    obtain ⟨k,hk',ek,uk,lk⟩ := S.answers_at (S.answers_sub hy hq) hc (d := d) (by rwa [← hk])
    rw [← hi] at li
    rw [← hk] at lk
    have := weight_pos d a.level.val M
    exact ⟨i*k,S.law₁.mul hi' hk',by rw [S.mul,ei,ek,hl],
      S.upper_shrink (S.upper_mul_game ui uk) he,ih _ (by omega) j li lk⟩

theorem lower_mul_game {L N : Lower M} {n : ℕ} {x y : W}
    (hx : S.lowerGame L n x) (hy : S.lowerGame N n y) :
    S.lowerGame (timesLower L N) n (x*y) := by
  rintro t ⟨u,hu,v,hv,h⟩
  exact S.answers_mul n h (hx u hu) (hy v hv)

end Setting
end Covering
