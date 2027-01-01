module

public import Covering.Precision

@[expose] public section
open Set Filter Topology
namespace Covering

variable {W B D : Type} [Monoid W] [TopologicalSpace W] [Monoid B] [Monoid D] [PartialOrder D]

structure Data (W B D : Type) [Monoid W] [TopologicalSpace W] [Monoid B] [Monoid D]
    [PartialOrder D] where
  R : Precision W
  op : IsOpenMap (fun p : W × W => p.1*p.2)
  F : W → B → Prop
  compact : ∀ b, IsClosed {w | F w b}
  P : W → D
  closed : ∀ e, IsClosed {w | e ≤ P w}
  mul : ∀ x y, P (x*y) = P x * P y
  mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d

namespace Data
variable (S : Data W B D)

def stage := stages (fullAlgebra D) S.F S.P

theorem sat (j : ℕ) : Saturated (fullAlgebra D) (S.stage j) := by
  cases j <;> unfold stage <;> rw [stages] <;>
    exact ⟨fun _ _ => closed_all fun _ => closed_all fun ht => closed_all fun _ => ht.closed _ _,
      fun h k T ht f => ht.mul (h T ht f) (k T ht f),
      fun h a b T ht f => ht.down (h T ht f) a b⟩

theorem stage_base {w b} (h : S.F w b) : S.stage 0 w b (S.P w) :=
  fun _ _ base => base _ _ _ ⟨h,mem_univ _,le_rfl⟩

theorem stage_raise {w b e j k} (h : S.stage j w b e) (le : j ≤ k) :
    S.stage k w b e := by
  induction le with
  | refl => exact h
  | step _ ih => exact fun _ _ base => base _ _ _ (Or.inl ih)

theorem stage_new {j w b e} (h : S.stage j w b e) (hw : w*w=w) (hb : b*b=b) (he : e*e=e) :
    S.stage (j+1) w b (e*S.P w*e) :=
  fun _ _ base => base _ _ _ (Or.inr ⟨hw,hb,e,h,he,rfl⟩)

def cert (j n l : ℕ) (x : W × B) (e : D) :=
  (∃ v, S.R.near n x.1 v ∧ S.stage j v x.2 e) ∧ ∀ w, S.R.near l x.1 w → S.P w ≤ e

theorem cert_relax {j n l j' n' l' : ℕ} {x e}
    (h : S.cert j n l x e) (a : j ≤ j') (b : n' ≤ n) (c : l ≤ l') :
    S.cert j' n' l' x e := by
  obtain ⟨⟨v,hv,hw⟩,hl⟩ := h
  exact ⟨⟨v,S.R.weaken b hv,S.stage_raise hw a⟩,fun w k => hl w (S.R.weaken c k)⟩

def refines (l k : ℕ) := l ≤ k ∧ ∀ x y w, S.R.near k (x*y) w →
  ∃ a b, w=a*b ∧ S.R.near l x a ∧ S.R.near l y b

theorem cert_mul {j n l k : ℕ} (h : S.refines l k) {x y : W × B} {a b}
    (hx : S.cert j n l x a) (hy : S.cert j n l y b) : S.cert j n k (x*y) (a*b) := by
  obtain ⟨⟨i,hi,gi⟩,bi⟩ := hx
  obtain ⟨⟨r,hr,gr⟩,br⟩ := hy
  refine ⟨⟨i*r,S.R.mul hi hr,(S.sat j).mul gi gr⟩,?_⟩
  intro w hw
  obtain ⟨u,v,rfl,hu,hv⟩ := h.2 _ _ _ hw
  rw [S.mul]
  exact S.mono (bi u hu) (br v hv)

variable [Finite B] [Finite D] [CompactSpace W] [FirstCountableTopology W]

theorem initial_control (n : ℕ) :
    ∃ l, n ≤ l ∧ ∀ w b, S.F w b → ∃ e, S.cert 0 n l (w,b) e := by
  let p (i : ℕ) (b : B) := ∀ x, S.F x b → ∃ e, S.cert 0 n i (x,b) e
  have up : ∀ i j, i ≤ j → ∀ b, p i b → p j b := by
    intro i j le b h x hx
    obtain ⟨e,he⟩ := h x hx
    exact ⟨e,S.cert_relax he le_rfl le_rfl le⟩
  obtain ⟨l,hl⟩ := Precision.uniform_finite p up fun b => by
    obtain ⟨k,hk⟩ := S.R.uniform_local (fun i x => S.F x b → ∃ e, S.cert 0 n i (x,b) e)
      fun x => by
        by_cases hx : S.F x b
        · obtain ⟨m,hm⟩ := S.R.bound_ball S.P S.closed x
          refine ⟨max n m,fun i hi u hu _ => ⟨S.P x,⟨x,
            S.R.symm (S.R.weaken (le_max_left _ _) hu),S.stage_base hx⟩,?_⟩⟩
          intro w hw
          exact hm _ (S.R.weaken (le_max_right _ _) (S.R.trans hu (S.R.weaken hi hw)))
        obtain ⟨m,hm⟩ := S.R.basis x _ (S.compact b).isOpen_compl hx
        exact ⟨m,fun _ _ u hu h => False.elim (hm u hu h)⟩
    exact ⟨k,hk k le_rfl⟩
  exact ⟨max n l,le_max_left _ _,fun x b => up _ _ (le_max_right _ _) b (hl b) x⟩

def approximate (j n d : ℕ) (c : B × D) :=
  ∀ u v, S.R.near d u (u*u) → S.R.near d u v → S.stage j v c.1 c.2 →
    ∃ p, p*p=p ∧ S.R.near n u p ∧ S.stage j p c.1 c.2 ∧
      ∀ w, S.R.near d u w → S.P w ≤ S.P p

omit [Finite B] [Finite D] [CompactSpace W] [FirstCountableTopology W] in
theorem approximate_up {j n i k : ℕ} (le : i ≤ k) {c} (h : S.approximate j n i c) :
    S.approximate j n k c := by
  intro u v hu hv hs
  obtain ⟨p,hp,hq,hr,hb⟩ := h u v (S.R.weaken le hu) (S.R.weaken le hv) hs
  exact ⟨p,hp,hq,hr,fun w hw => hb w (S.R.weaken le hw)⟩

theorem approx_control [T2Space W] [ContinuousMul W] (j n : ℕ) :
    ∃ d, n ≤ d ∧ ∀ c, S.approximate j n d c := by
  obtain ⟨d,hd⟩ := Precision.uniform_finite (S.approximate j n)
    (fun _ _ le _ => S.approximate_up le) fun c => by
      by_contra hn
      have bad (i) : ∃ u v, S.R.near i u (u*u) ∧ S.R.near i u v ∧ S.stage j v c.1 c.2 ∧
          ¬∃ p, p*p=p ∧ S.R.near n u p ∧ S.stage j p c.1 c.2 ∧
            ∀ w, S.R.near i u w → S.P w ≤ S.P p := by
        by_contra! h
        exact hn ⟨i,h⟩
      choose u v hu hv hs no using bad
      obtain ⟨p,φ,hφ,hp⟩ := CompactSpace.tendsto_subseq u
      have he : p*p=p := tendsto_nhds_unique (hp.mul hp)
        (S.R.track hφ.tendsto_atTop hp (fun i => hu (φ i)))
      have hc := (S.sat j).closed c.1 c.2
      have hg : S.stage j p c.1 c.2 := hc.mem_of_tendsto
        (S.R.track hφ.tendsto_atTop hp (t := v ∘ φ) (fun i => hv (φ i)))
        (Eventually.of_forall fun i => hs (φ i))
      obtain ⟨m,hm⟩ := S.R.bound_ball S.P S.closed p
      obtain ⟨k,hk,hz⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop m)).and
        (hp.eventually ((S.R.opens (max n m) p).mem_nhds (S.R.refl _ _)))).exists
      exact no (φ k) ⟨p,he,S.R.symm (S.R.weaken (le_max_left _ _) hz),hg,fun w hw =>
        hm w (S.R.trans (S.R.weaken (le_max_right _ _) hz) (S.R.weaken hk hw))⟩
  exact ⟨max n d,le_max_left _ _,fun c => S.approximate_up (le_max_right _ _) (hd c)⟩

end Data
end Covering
