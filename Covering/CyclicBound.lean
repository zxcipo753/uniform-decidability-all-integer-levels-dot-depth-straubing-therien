module

public import Covering.CyclicList

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Monoid M] [Finite M] {I : Input A M}
  {b : Basis} {w c : Sizes} {n : ℕ} {T U p q : List (Row M)} {r : Row M}

theorem extend_recorded (h : recorded I b w c T p n r) (full : T ⊆ U) (pre : p ⊆ q) :
    recorded I b w c U q n r := by
  have next {k a} : listed T k a → listed U k a :=
    fun ⟨z,m,g⟩ => ⟨z,full m,g⟩
  refine ⟨h.1,?_⟩
  cases h.2 with
  | atom law =>
    obtain ⟨v,m,k,g⟩ := law
    refine .atom ⟨v,m,k,?_⟩
    intro i hi D hD
    rcases g i hi D hD with e|⟨e,a,o,z,d⟩
    · exact Or.inl e
    exact Or.inr ⟨e,a,o,z,next d⟩
  | weaken m a d f => exact .weaken (pre m) a d f
  | product m a g d f => exact .product (pre m) (pre a) g d f
  | low m a ins t =>
    refine .low (pre m) a ins ?_
    intro D hD
    obtain ⟨e,z,hz⟩ := t D hD
    exact ⟨e,z,next hz⟩
  | high m a ins t =>
    refine .high (pre m) a ins ?_
    intro D hD R hR
    obtain ⟨z,hz,e⟩ := t D hD R hR
    exact ⟨z,hz,next e⟩

def history (I : Input A M) (b : Basis) (w c : Sizes) (T : List (Row M))
    (n : ℕ) (p : List (Row M)) :=
  ∀ u s v, p=u++s::v → recorded I b w c T u n s

theorem history_snoc (r : Row M) :
    history I b w c T n (p++[r]) ↔ history I b w c T n p ∧ recorded I b w c T p n r := by
  constructor
  · intro h
    refine ⟨?_,h p r [] rfl⟩
    rintro u s v e
    exact h u s (v++[r]) (by rw [e,List.append_assoc]; rfl)
  rintro ⟨h,m⟩ u s v e
  cases v using List.reverseRecOn with
  | nil =>
    obtain ⟨rfl,k⟩ := List.append_inj e (by
      have l := congrArg List.length e
      simp at l ⊢
      omega)
    obtain rfl := (List.cons.inj k).1
    exact m
  | append_singleton v z =>
    rw [← List.cons_append,← List.append_assoc] at e
    exact h u s v (List.append_inj e (by have l := congrArg List.length e; simp at l ⊢; omega)).1

theorem history_short (h : history I b w c T n p) :
    ∃ q, q.Nodup ∧ q ⊆ p ∧ p ⊆ q ∧ history I b w c T n q := by
  classical
  induction p using List.reverseRecOn with
  | nil => exact ⟨[],by simp,by simp,by simp,h⟩
  | append_singleton p r ih =>
    obtain ⟨a,m⟩ := (history_snoc r).mp h
    obtain ⟨q,nd,l,t,k⟩ := ih a
    by_cases z : r ∈ q
    · refine ⟨q,nd,fun _ e => List.mem_append_left _ (l e),?_,k⟩
      intro i hi
      rcases List.mem_append.mp hi with e|e
      · exact t e
      rwa [List.mem_singleton.mp e]
    refine ⟨q++[r],List.nodup_reverse.mp (by simp [nd,z]),
      fun _ e => List.mem_append.mpr ((List.mem_append.mp e).imp_left (fun j => l j)),
      fun _ e => List.mem_append.mpr ((List.mem_append.mp e).imp_left (fun j => t j)),?_⟩
    exact (history_snoc _).mpr ⟨k,extend_recorded m (List.Subset.refl _) t⟩

theorem shorten (h : finiteList I b w c n T) (S : Set M) (q : paths T S) :
    ∃ U, U.Nodup ∧ U.length ≤ Nat.card (C M w c n) ∧
      finiteList I b w c n U ∧ paths U S := by
  classical
  obtain ⟨U,nd,_,t,k⟩ := history_short (show history I b w c T n T from h)
  obtain ⟨r,m,g⟩ := q
  refine ⟨U,nd,?_,fun a s v e => extend_recorded (k a s v e) t (List.Subset.refl _),
    r,t m,g⟩
  have rep (x : ↥U.toFinset) : ∃ a : C M w c n, x.val=row w c n a := by
    obtain ⟨p,u,e⟩ := List.append_of_mem (List.mem_toFinset.mp x.property)
    exact (k p x.val u e).1
  choose f hf using rep
  have inj : Function.Injective f := by
    intro x y e
    exact Subtype.ext ((hf x).trans ((congrArg _ e).trans (hf y).symm))
  simpa only [Nat.card_eq_fintype_card (α := ↥U.toFinset),Fintype.card_coe,List.toFinset_card_of_nodup nd] using Nat.card_le_card_of_injective f inj

end
end Cyclic
end Covering
