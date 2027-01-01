module

public import Covering.UpperStep

@[expose] public section
open Set
namespace Covering

variable {W X M A B : Type}

def budget (f : B → ℕ) (l : List B) := (l.map f).sum

theorem budget_mem (f : B → ℕ) {l : List B} {t : B} (h : t ∈ l) : f t ≤ budget f l := by
  induction l with
  | nil => simp at h
  | cons u l ih =>
    have e : budget f (u::l)=f u + budget f l := by simp [budget]
    rw [e]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    exact (ih h).trans (Nat.le_add_left _ _)

def depth : Tree M → ℕ
  | .node _ l => 1 + (l.map depth).sum

noncomputable def cost : Request M → ℕ
  | .node v l => weight (budget depth v.forest) v.level.val M + (l.map cost).sum

namespace Setting

variable [TopologicalSpace W] [Monoid W] [Monoid M] (S : Setting A W M)

theorem upper_realized {t : Tree M} {U : Set M} (ht : contained U t)
    {x : W} {d : ℕ} (hd : depth t ≤ d) (h : S.follows U d x) : upperReal S.hi S.μ x t := by
  revert ht x d
  apply Tree.pieces_induction (P := fun t => contained U t → ∀ {x d}, depth t ≤ d →
    S.follows U d x → upperReal S.hi S.μ x t) t
  intro m l _ ih hc x d hd h
  rw [depth] at hd
  rw [contained] at hc
  cases d with
  | zero => omega
  | succ d =>
    rw [follows] at h
    obtain ⟨y,hy,hm,hr⟩ := h m hc.1
    rw [upperReal]
    refine ⟨y,hy,hm,?_⟩
    intro u hu
    exact ih u hu (hc.2 u hu) ((budget_mem depth hu).trans
      (show (l.map depth).sum ≤ d by omega)) hr

theorem vertex_realized {v : Vertex M} {a : Color M} {x : W} (h : supports a v)
    (hx : S.μ x=a.label) (hu : S.upperGame a.upper (budget depth v.forest) x) :
    S.μ x=v.label ∧ ∀ t ∈ v.forest, upperReal S.hi S.μ x t := by
  refine ⟨hx.trans h.1.symm,?_⟩
  intro t ht
  obtain ⟨U,hU,hc⟩ := h.2.2 t ht
  exact S.upper_realized hc (budget_mem depth ht) (hu U hU)

theorem expansion_realized {r : Request M} {t : Template (Color M)}
    (he : Expands t r) {x : W} {n : ℕ} (h : S.answers n t x) (le : cost r ≤ n) :
    ∃ y, S.lo.rel x y ∧ realizes S.lo S.hi S.μ y r := by
  induction he generalizing x n with
  | @here U l v k a ha hs _ ih =>
    rw [cost,hs.2.1] at le
    obtain ⟨y,hy,my,uy,ly⟩ := S.answers_at h ha (d := budget depth v.forest) (by omega)
    obtain ⟨mv,uv⟩ := S.vertex_realized hs my uy
    refine ⟨y,hy,?_⟩
    rw [realizes]
    exact ⟨mv,uv,fun u hu => ih u hu ly ((budget_mem cost hu).trans
      (show (k.map cost).sum ≤ _ by omega))⟩
  | jump ht _ ih =>
    apply ih (S.answers_sub h _) le
    rw [Tree.pieces]
    exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨_,ht,self_piece _⟩)

theorem record_realized {a : Color M} {L : Lower M} {r : Request M}
    (h : served a L r) (all : ∀ d n, S.servesAll a L d n) :
    ∃ x, realizes S.lo S.hi S.μ x r := by
  cases r with
  | node v l =>
    rw [served] at h
    obtain ⟨x,mx,ux,lx⟩ := all (budget depth v.forest) (budget cost l)
    obtain ⟨mv,uv⟩ := S.vertex_realized h.1 mx ux
    refine ⟨x,?_⟩
    rw [realizes]
    refine ⟨mv,uv,?_⟩
    intro u hu
    obtain ⟨t,ht,he⟩ := h.2 u hu
    exact S.expansion_realized he (lx t ht) (budget_mem cost hu)

variable [CompactSpace W] [T2Space W] [Finite M] [Fintype X]
variable {G : Frame X (Color M)} {K : ℕ} {ω : W → W}
variable (power : S.Powers ω) (anti : ∀ i j, G.rel i j → G.rel j i → i=j)
    (cons : consistent G (Table S.atoms S.alph G K))
include power anti cons

theorem sound_budget (N : ℕ) : ∀ a L, Table S.atoms S.alph G K a L →
    ∀ d n, weight d a.level.val M + n ≤ N → S.servesAll a L d n := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have old : S.smaller G K N :=
      fun a L h d n lt => ih _ lt a L h d n le_rfl
    intro a L h
    induction h with
    | atom hm ha _ hc =>
      obtain ⟨x,_,rfl⟩ := hm
      intro d n _
      exact ⟨x,ha.1.symm,S.const_upper x d ha.2,fun t ht => S.const_answers x n (hc t ht)⟩
    | mul _ _ hp ib ic =>
      intro d n le
      obtain ⟨x,mx,ux,lx⟩ := ib d n (by rwa [← hp.2.1])
      obtain ⟨y,my,uy,ly⟩ := ic d n (by rwa [← hp.2.2.1])
      exact ⟨x*y,by rw [S.mul,mx,my,hp.1],S.upper_shrink (S.upper_mul_game ux uy) hp.2.2.2,
        S.lower_mul_game lx ly⟩
    | relax _ hb hl he _ hs prev =>
      intro d n le
      obtain ⟨x,mx,ux,lx⟩ := prev d n ((Nat.add_le_add_right (weight_lower d M hl) n).trans le)
      exact ⟨x,mx.trans hb.symm,S.upper_shrink ux he,fun t ht => lx t (hs ht)⟩
    | @lower a L Z _ hm he hl _ hf ha prev =>
      intro d n le
      have := weight_pos d a.level.val M
      exact S.lower_step anti cons old power (prev d n le) (by omega) hm he hl hf ha
    | @upper a L Z _ hm he hl hj hs prev =>
      intro d n le
      have small := weight_lower d M (Nat.le_succ a.level.val)
      exact S.upper_step anti cons old power (prev d n ((Nat.add_le_add_right small n).trans le))
        hm he hl hj hs le

theorem sound_table (a : Color M) (L : Lower M) (h : Table S.atoms S.alph G K a L)
    (r : Request M) (hr : served a L r) : ∃ x, realizes S.lo S.hi S.μ x r :=
  S.record_realized hr fun d n => S.sound_budget power anti cons _ a L h d n le_rfl

omit anti cons in
theorem sound_query {U : Set M} (cert : certificate S.atoms S.alph G K U) :
    Pointlike S.hi S.μ U :=
  sound_of_realization S.lo S.hi S.μ S.fibers (S.sound_table power cert.1.2.2.2.2.1) cert

end Setting
end Covering
