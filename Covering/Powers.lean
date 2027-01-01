module

public import Covering.Games

@[expose] public section
open Set Filter Topology
namespace Covering
theorem everywhere_root {B : Type} {p : B → Prop} {t : Tree B} (h : everywhere p t) :
    p t.root := by
  cases t
  rw [everywhere_node] at h
  exact h.1

theorem everywhere_piece {B : Type} {p : B → Prop} {t u : Tree B}
    (h : everywhere p t) (hu : u ∈ t.pieces) : everywhere p u := by
  revert h hu
  apply Tree.pieces_induction (P := fun t => everywhere p t → u ∈ t.pieces → everywhere p u) t
  intro a l _ ih ht h
  rw [Tree.pieces] at h
  rcases h with rfl|h
  · exact ht
  obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp h
  rw [everywhere_node] at ht
  exact ih s hs (ht.2 s hs) h

namespace Setting

variable {A W M : Type} [TopologicalSpace W] [Monoid W] [Monoid M]
variable (S : Setting A W M)

structure Powers (ω : W → W) : Prop where
  lim : ∀ w, Tendsto (fun n : ℕ => w ^ n.factorial) atTop (𝓝 (ω w))
  low : ∀ v w, S.alph (S.μ v)=S.alph (S.μ w) →
    S.lo.rel (ω w*w) (ω w*v*ω w)
  high : ∀ v w, S.lo.rel v w → S.hi.rel (ω w*w) (ω w*v*ω w)

theorem const_follows (x : W) (n : ℕ) {U : Set M} (h : U ⊆ {S.μ x}) :
    S.follows U n x := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [follows]
    exact fun _ hi => ⟨x,S.hi.refl _,(show _ = S.μ x from h hi).symm,ih⟩

theorem const_upper (x : W) (n : ℕ) {E : Families M} (h : E ≤ Families.down {S.μ x}) :
    S.upperGame E n x := fun _ hu => S.const_follows x n (h hu).2

theorem const_answers (x : W) (n : ℕ) {t : Template (Color M)}
    (h : everywhere (fun U => U.Nonempty ∧ ∀ a ∈ U, atomColor (S.μ x) a) t) :
    S.answers n t x := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    rw [answers]
    intro r hr a ha d hd
    have k := everywhere_piece h hr
    have eq := (everywhere_root k).2 a ha
    have := weight_pos d a.level.val M
    exact ⟨x,S.lo.refl _,eq.1.symm,S.const_upper x d eq.2,ih _ (by omega) k⟩

variable [CompactSpace W] [T2Space W]

theorem follows_closed (U : Set M) (n : ℕ) : IsClosed {x | S.follows U n x} := by
  induction n with
  | zero => simp [follows]
  | succ n ih =>
    simp only [follows]
    apply closed_all
    intro i
    apply closed_all
    intro _
    apply closed_some
    exact (S.hi.closed_rel continuous_fst continuous_snd).inter
      (((S.fibers i).inter ih).preimage continuous_snd)

theorem upper_closed_game (E : Families M) (d : ℕ) : IsClosed {x | S.upperGame E d x} :=
  closed_all fun U => closed_all fun _ => S.follows_closed U d

theorem answers_closed (n : ℕ) (t : Template (Color M)) : IsClosed {x | S.answers n t x} := by
  induction n using Nat.strong_induction_on generalizing t with
  | h n ih =>
    conv => arg 1; ext x; change S.answers n t x; rw [answers]
    apply closed_all
    intro u
    apply closed_all
    intro _
    apply closed_all
    intro a
    apply closed_all
    intro _
    apply closed_all
    intro d
    apply closed_all
    intro hd
    apply closed_some
    have := weight_pos d a.level.val M
    exact (S.lo.closed_rel continuous_fst continuous_snd).inter
      (((S.fibers a.label).inter ((S.upper_closed_game a.upper d).inter
        (ih (n-weight d a.level.val M) (by omega) u))).preimage continuous_snd)

theorem lower_closed_game (L : Lower M) (n : ℕ) : IsClosed {x | S.lowerGame L n x} :=
  closed_all fun t => closed_all fun _ => S.answers_closed n t

omit [CompactSpace W] [T2Space W] [TopologicalSpace W] in
theorem pow_mem {P : W → Prop} {w : W} (h : P w)
    (hm : ∀ x y, P x → P y → P (x*y)) (n : ℕ) (hn : 0 < n) : P (w^n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e : n=0
    · rw [e,pow_one]
      exact h
    rw [pow_succ]
    exact hm _ _ (ih (by omega)) h

theorem flanks {ω : W → W} (p : S.Powers ω) {m : M} {E : Families M} {L : Lower M}
    {n d : ℕ} {w : W} (hm : m*m=m) (he : E*E=E) (hl : timesLower L L=L)
    (hw : S.μ w=m) (hu : S.upperGame E d w) (hv : S.lowerGame L n w) :
    (S.μ (ω w)=m ∧ S.upperGame E d (ω w) ∧ S.lowerGame L n (ω w)) ∧
    (S.μ (ω w*w)=m ∧ S.upperGame E d (ω w*w) ∧ S.lowerGame L n (ω w*w)) := by
  let P (x : W) := S.μ x=m ∧ S.upperGame E d x ∧ S.lowerGame L n x
  have hc : IsClosed {x | P x} := (S.fibers m).inter
    ((S.upper_closed_game E d).inter (S.lower_closed_game L n))
  have mul (x y) (hx : P x) (hy : P y) : P (x*y) :=
    ⟨by rw [S.mul,hx.1,hy.1,hm],he ▸ S.upper_mul_game hx.2.1 hy.2.1,
      hl ▸ S.lower_mul_game hx.2.2 hy.2.2⟩
  have base : P w := ⟨hw,hu,hv⟩
  have lim : P (ω w) := hc.mem_of_tendsto (p.lim w) (Eventually.of_forall fun i =>
    pow_mem base mul _ (Nat.factorial_pos i))
  exact ⟨lim,mul _ _ lim base⟩

end Setting
end Covering
