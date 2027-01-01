module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Covering.Domain

@[expose] public section
open Set
namespace Covering
variable {C A B X : Type}

inductive Weak (r : A → B → Prop) : Tree A → Tree B → Prop
  | hit {a b l k} (root : r a b) (kids : ∀ t ∈ l, Weak r t (.node b k)) : Weak r (.node a l) (.node b k)
  | skip {b k t u} (mem : u ∈ k) (below : Weak r t u) : Weak r t (.node b k)

namespace Weak

theorem at_root {r : A → B → Prop} {a b l k} (h : r a b)
    (kids : ∀ t ∈ l, Weak r t (.node b k)) :
    Weak r (.node a l) (.node b k) := by
  exact .hit h kids

theorem refl {r : A → A → Prop} (h : ∀ a, r a a) (t : Tree A) : Weak r t t := by
  apply Tree.pieces_induction (P := fun u => Weak r u u) t
  intro a l _ ih
  exact .hit (h a) fun u hu => .skip hu (ih u hu)

theorem compose {r : A → B → Prop} {s : B → C → Prop} {p : A → C → Prop}
    (tr : ∀ {a b c}, r a b → s b c → p a c)
    {u : Tree A} {v : Tree B} {w : Tree C} (h : Weak r u v) (g : Weak s v w) :
    Weak p u w := by
  induction g generalizing u with
  | skip m _ ih => exact .skip m (ih h)
  | @hit b c k l e kids ih =>
    revert h
    apply Tree.pieces_induction (P := fun t => Weak r t (.node b k) → Weak p t (.node c l)) u
    intro a f _ it ht
    cases ht with
    | hit d hk => exact .hit (tr d e) fun t m => it t m (hk t m)
    | skip m sub => exact ih _ m sub

theorem transport {r : A → B → Prop} (F : Frame X A) (G : Frame X B)
    (ord : ∀ {x y}, G.rel x y → F.rel x y)
    (ok : ∀ {x a b}, r a b → G.allows x b → F.allows x a)
    {t u} (h : Weak r t u) {x} (v : G.above x u) : F.above x t := by
  induction h generalizing x with
  | hit ha _ ih =>
    rw [Frame.above] at v ⊢
    obtain ⟨y,hy,hb,hk⟩ := v
    exact ⟨y,ord hy,ok ha hb,fun i hi => ih i hi (by
      rw [Frame.above]; exact ⟨y,G.refl _,hb,hk⟩)⟩
  | skip m _ ih =>
    rw [Frame.above] at v
    obtain ⟨y,hy,_,hk⟩ := v
    exact F.down (ord hy) (ih (hk _ m))

end Weak

namespace Frame
variable [Fintype X] (G : Frame X A)

theorem successor_mem {s t : X} :
    t ∈ successors G s ↔ G.rel s t ∧ ¬ G.rel t s := by simp [successors]

theorem count_chains (S : Finset X) (h : ∀ t ∈ S, successors G t ⊆ S) :
    1 + ∑ t ∈ S, 2 ^ (successors G t).card ≤ (2 : ℕ) ^ S.card := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · simp
    obtain ⟨s,hs,big⟩ := S.exists_max_image (fun t => (successors G t).card) hne
    have sub (t) (ht : t ∈ S) : successors G t ⊆ S.erase s := by
      intro a ha
      apply Finset.mem_erase.mpr
      refine ⟨?_,h t ht ha⟩
      rintro rfl
      have m := (G.successor_mem).mp ha
      exact (jump_card G m.1 m.2).not_ge (big t ht)
    have prev := ih _ (Finset.erase_ssubset hs) fun t ht => sub t (Finset.mem_of_mem_erase ht)
    have le := Nat.pow_le_pow_right (n := 2) (by decide) (Finset.card_le_card (sub _ hs))
    rw [← Finset.sum_erase_add _ _ hs,← Nat.add_assoc]
    refine (Nat.add_le_add prev le).trans ?_
    rw [← Nat.mul_two,← pow_succ,Finset.card_erase_of_mem hs,Nat.sub_add_cancel (Finset.card_pos.mpr hne)]

theorem unroll_sharp (n : ℕ) (s : X) :
    vertices (unroll G n s) ≤ 2 ^ (successors G s).card := by
  induction n generalizing s with
  | zero =>
    simp only [unroll,vertices_node,List.map_nil,List.sum_nil,Nat.add_zero]
    exact Nat.one_le_pow _ _ (by decide)
  | succ n ih =>
    rw [unroll,vertices_node,List.map_map,Finset.sum_map_toList]
    refine le_trans (Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ih i) 1) (G.count_chains _ ?_)
    intro t ht a ha
    obtain ⟨h₁,h₂⟩ := G.successor_mem.mp ht
    obtain ⟨h₃,_⟩ := G.successor_mem.mp ha
    exact G.successor_mem.mpr ⟨G.trans h₁ h₃,fun e => h₂ (G.trans h₃ e)⟩

theorem unroll_fits (s : X) (n : ℕ) :
    1 + vertices (unroll G n s) ≤ 2 ^ Fintype.card X := by
  have lt : (successors G s).card < Fintype.card X := by
    rw [← Finset.card_univ]
    refine Finset.card_lt_card ⟨Finset.subset_univ _,fun h => ?_⟩
    exact (G.successor_mem.mp (h (Finset.mem_univ s))).2 (G.refl s)
  refine le_trans (Nat.add_le_add_left (G.unroll_sharp n s) 1) ?_
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide) lt)
  rw [pow_succ,Nat.mul_two]
  exact Nat.add_le_add_right (Nat.one_le_pow _ _ (by decide)) _

theorem unroll_dominates (anti : ∀ x y, G.rel x y → G.rel y x → x=y)
    (t : Tree A) (s : X) (h : G.above s t) (n : ℕ) (k : (successors G s).card ≤ n) :
    Weak (fun a x => G.allows x a) t (unroll G n s) := by
  revert s n
  apply Tree.pieces_induction (P := fun u => ∀ s, G.above s u → ∀ n, (successors G s).card ≤ n →
    Weak (fun a x => G.allows x a) u (unroll G n s)) t
  intro a l _ ih s ht n hn
  rw [above] at ht
  obtain ⟨p,hp,ha,hk⟩ := ht
  have here (m : ℕ) (le : (successors G p).card ≤ m) :
      Weak (fun a x => G.allows x a) (.node a l) (unroll G m p) := by
    have kids (t) (h : t ∈ l) := ih t h p (hk t h) m le
    cases m <;> rw [unroll] at kids ⊢ <;> exact .hit ha kids
  by_cases e : G.rel p s
  · obtain rfl := anti _ _ hp e
    exact here n hn
  have lt := jump_card G hp e
  cases n with
  | zero => omega
  | succ n =>
    rw [unroll]
    exact .skip (List.mem_map.mpr ⟨p,Finset.mem_toList.mpr (G.successor_mem.mpr ⟨hp,e⟩),rfl⟩)
      (here n (by omega))

end Frame
end Covering
