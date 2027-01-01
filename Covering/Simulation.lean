module

public import Covering.Powers

@[expose] public section
open Set
namespace Covering
variable {X M : Type}

theorem mapped_piece {G : Frame X (Color M)} {t u : Template (Color M)} {p : X}
    (h : maps G p t) (hu : u ∈ t.pieces) :
    ∃ s, G.rel p s ∧ (∀ a ∈ u.root, G.allows s a) ∧ maps G s u := by
  revert p hu
  apply Tree.pieces_induction (P := fun t => ∀ {p}, maps G p t → u ∈ t.pieces →
    ∃ s, G.rel p s ∧ (∀ a ∈ u.root, G.allows s a) ∧ maps G s u) t
  intro A l _ ih p hp hx
  rw [maps] at hp
  obtain ⟨q,hq,ha,hk⟩ := hp
  rw [Tree.pieces] at hx
  rcases hx with rfl|hx
  · exact ⟨q,hq,ha,by rw [maps]; exact ⟨q,G.refl q,ha,hk⟩⟩
  obtain ⟨v,hv,hu⟩ := mem_iUnion₂.mp hx
  obtain ⟨s,hs,ha',hm⟩ := ih v hv (hk v hv) hu
  exact ⟨s,G.trans hq hs,ha',hm⟩

variable [Fintype X] {G : Frame X (Color M)}
variable (anti : ∀ i j, G.rel i j → G.rel j i → i=j)

include anti in
theorem unroll_piece {p s : X} (h : G.rel p s) (k : ℕ) (hk : (successors G p).card ≤ k) :
    ∃ l, (successors G s).card ≤ l ∧
      decorated G (unroll G l s) ∈ (decorated G (unroll G k p)).pieces := by
  classical
  by_cases hs : G.rel s p
  · obtain rfl := anti _ _ h hs
    exact ⟨k,hk,self_piece _⟩
  have := jump_card G h hs
  cases k with
  | zero => omega
  | succ k =>
    have mem : s ∈ successors G p := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,hs⟩
    refine ⟨k,by omega,?_⟩
    rw [unroll,decorated,Tree.pieces]
    apply mem_insert_of_mem
    exact mem_iUnion₂.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr
      ⟨s,Finset.mem_toList.mpr mem,rfl⟩,rfl⟩,self_piece _⟩

theorem unroll_label {s : X} {a : Color M} (ha : G.allows s a) (k : ℕ) :
    a ∈ (decorated G (unroll G k s)).root := by
  cases k <;> rw [unroll,decorated] <;> exact ha

namespace Setting

variable {A W : Type} [TopologicalSpace W] [Monoid W] [Monoid M]
variable (S : Setting A W M)

include anti in
theorem simulate (n : ℕ) {x : W} {p : X} {k : ℕ}
    (hk : (successors G p).card ≤ k)
    (h : S.answers n (decorated G (unroll G k p)) x)
    {t : Template (Color M)} (ht : maps G p t) : S.answers n t x := by
  induction n using Nat.strong_induction_on generalizing p k x t with
  | h n ih =>
    rw [answers]
    intro u hu a ha d hd
    obtain ⟨s,hs,labels,hm⟩ := mapped_piece ht hu
    obtain ⟨l,hl,hp⟩ := unroll_piece anti hs k hk
    obtain ⟨y,hy,he,hr,ht'⟩ := S.answers_at (S.answers_sub h hp)
      (unroll_label (labels a ha) l) hd
    have := weight_pos d a.level.val M
    exact ⟨y,hy,he,hr,ih _ (by omega) hl ht' hm⟩

def smaller (G : Frame X (Color M)) (K N : ℕ) :=
  ∀ a L, Table S.atoms S.alph G K a L → ∀ d n,
    weight d a.level.val M + n < N → S.servesAll a L d n

variable {K N : ℕ} (cons : consistent G (Table S.atoms S.alph G K))
    (old : S.smaller G K N)
include anti cons old

omit anti in
theorem at_state {s : X} {a : Color M} (h : G.allows s a) {d n : ℕ}
    (lt : weight d a.level.val M + n < N) :
    ∃ x, S.μ x=a.label ∧ S.upperGame a.upper d x ∧
      S.answers n (decorated G (unroll G (Fintype.card X) s)) x := by
  obtain ⟨L,hL,hu⟩ := cons s a h
  obtain ⟨x,hx,he,hl⟩ := old a L hL d n lt
  exact ⟨x,hx,he,hl _ hu⟩

theorem free_response {t : Template (Color M)} {s : X} (ht : maps G s t)
    {a : Color M} (ha : a ∈ t.root) (d n : ℕ)
    (lt : weight d a.level.val M + n < N) :
    ∃ x, S.μ x=a.label ∧ S.upperGame a.upper d x ∧ S.answers n t x := by
  obtain ⟨p,_,hp,h⟩ := mapped_piece ht (self_piece t)
  obtain ⟨x,hx,he,hl⟩ := S.at_state cons old (hp a ha) lt
  exact ⟨x,hx,he,S.simulate anti n (Finset.card_le_univ _) hl h⟩

theorem joint_response {a : Color M} {L : Lower M} {Z : Families M}
    (hj : joint G a L Z) {U : Set M} (hu : U ∈ Z.val) {i : M} (hi : i ∈ U)
    (d n : ℕ) (lt : weight d (H M) M + (weight (d+1) a.level.val M+n) < N) :
    ∃ v w, S.μ v=i ∧ S.follows U d v ∧ S.lo.rel v w ∧ S.μ w=a.label ∧
      S.upperGame a.upper (d+1) w ∧ S.lowerGame L n w := by
  obtain ⟨s,p,hsp,hs,hp,hm⟩ := hj U hu i hi
  obtain ⟨v,hv,he,hl⟩ := S.at_state cons old hs (d := d)
    (n := weight (d+1) a.level.val M+n) lt
  obtain ⟨l,hcard,ht⟩ := unroll_piece anti hsp _ (Finset.card_le_univ _)
  obtain ⟨w,hvw,hw,gu,gl⟩ := S.answers_at (S.answers_sub hl ht) (unroll_label hp l)
    (d := d+1) (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at gl
  exact ⟨v,w,hv,he U ⟨Z.property.1 _ hu,Subset.rfl⟩,hvw,hw,gu,
    fun t h => S.simulate anti n hcard gl (hm t h)⟩

end Setting
end Covering
