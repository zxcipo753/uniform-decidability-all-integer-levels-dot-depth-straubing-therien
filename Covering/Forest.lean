module

public import Covering.Green

public import Covering.Runs

@[expose] public section
open Set
namespace Covering

variable {W B D : Type} [Monoid W] [TopologicalSpace W] [Monoid B] [Monoid D]

def sameTag (R : Precision W) (d : ℕ) (x y : W × B) :=
  R.near d x.1 y.1 ∧ x.2=y.2

def forest (R : Precision W) (d : ℕ) (F : W × B → D → Prop) : ℕ → W × B → D → Prop
  | 0 => F
  | n+1 => fun x e =>
    forest R d F n x e ∨
    (∃ y z a b, forest R d F n y a ∧ forest R d F n z b ∧ x=y*z ∧ e=a*b) ∨
    (∃ u, sameTag R d u (u*u) ∧ e*e=e ∧
      Plus (fun y => sameTag R d u y ∧ forest R d F n y e) x)

/-- The bounded-height factorization forest principle used here, with
the finite tag (word congruence class, label, ordered coordinate). -/
def Simon (R : Precision W) (B D : Type) [Monoid B] [Monoid D] :=
  ∀ d (F : W × B → D → Prop), ∃ h, ∀ x,
    Plus (fun y => ∃ e, F y e) x → ∃ e, forest R d F h x e

namespace Data
variable [PartialOrder D] (S : Data W B D)

theorem plus_tag {A : W × B → Prop} {d : ℕ} {u x : W × B}
    (tag : sameTag S.R d u (u*u)) (f : ∀ y, A y → sameTag S.R d u y)
    (h : Plus A x) : sameTag S.R d u x := by
  induction h with
  | one a => exact f _ a
  | cons a _ ih =>
    have k := f _ a
    exact ⟨S.R.trans tag.1 (S.R.mul k.1 ih.1),
      tag.2.trans (congrArg₂ (· * ·) k.2 ih.2)⟩

theorem run_witness {A : W × B → Prop} {j d l : ℕ} {x : W × B} {e : D}
    (he : e*e=e) (f : ∀ y, A y → S.cert j d l y e)
    (h : Plus A x) : ∃ v, S.R.near d x.1 v ∧ S.stage j v x.2 e := by
  induction h with
  | one a => exact (f _ a).1
  | cons a _ ih =>
    obtain ⟨v,hv,sv⟩ := (f _ a).1
    obtain ⟨w,hw,sw⟩ := ih
    exact ⟨v*w,S.R.mul hv hw,he ▸ (S.sat j).mul sv sw⟩

def small [Finite D] (j n l k : ℕ) (x : W × B) := ∃ e, S.cert j n l x e ∧ depthJ e ≤ k
def run (j d l : ℕ) (u : W × B) (e : D) (x : W × B) :=
  sameTag S.R d u x ∧ S.cert j d l x e

theorem run_collapse [Finite D] {j n d l m r k : ℕ}
    (dl : d ≤ l) (lm : S.refines l m) (mr : S.refines m r)
    (control : ∀ c, S.approximate j n d c)
    {u x : W × B} {e : D} (ht : sameTag S.R d u (u*u))
    (he : e*e=e) (rk : depthJ e ≤ k+1) (h : Plus (S.run j d l u e) x) :
    S.cert j d r x e ∨ S.small (j+1) n r k x := by
  have hw := S.run_witness he (fun _ hx => hx.2) h
  rcases h.three with ha|⟨a,b,ha,hb,rfl⟩|⟨a,b,c,ha,hb,hc,rfl⟩
  · exact Or.inl (S.cert_relax ha.2 le_rfl le_rfl (lm.1.trans mr.1))
  · exact Or.inl (S.cert_relax (he ▸ S.cert_mul lm ha.2 hb.2) le_rfl le_rfl mr.1)
  have tag := S.plus_tag ht (fun y (hy : S.run j d l u e y) => hy.1) h
  have mid := S.plus_tag ht (fun y (hy : S.run j d l u e y) => hy.1) hb
  let t := a*b*c
  have sq : S.R.near d t.1 (t.1*t.1) :=
    S.R.trans (S.R.symm tag.1) (S.R.trans ht.1 (S.R.mul tag.1 tag.1))
  have bi : t.2*t.2=t.2 :=
    (congrArg₂ (· * ·) tag.2.symm tag.2.symm).trans (ht.2.symm.trans tag.2)
  obtain ⟨v,hv,sv⟩ := hw
  obtain ⟨p,ip,hp,sp,bd⟩ := control (t.2,e) t.1 v sq hv sv
  have newbound (w) (h' : S.R.near r t.1 w) : S.P w ≤ e*S.P p*e := by
    obtain ⟨z,c',rfl,hz,hc'⟩ := mr.2 (a*b).1 c.1 w h'
    obtain ⟨a',b',rfl,ha',hb'⟩ := lm.2 a.1 b.1 z hz
    rw [S.mul,S.mul]
    exact S.mono (S.mono (ha.2.2 _ ha') (bd _ (S.R.trans (S.R.symm tag.1)
      (S.R.trans mid.1 (S.R.weaken dl hb'))))) (hc.2.2 _ (S.R.weaken lm.1 hc'))
  by_cases le : e*S.P p*e ≤ e
  · exact Or.inl ⟨⟨v,hv,sv⟩,fun w hw => (newbound w hw).trans le⟩
  have small := correction_drop S.mono he (stages_bound S.F S.P S.mono S.mul S.closed j sp) le
  exact Or.inr ⟨e*S.P p*e,⟨⟨p,hp,S.stage_new sp ip bi he⟩,newbound⟩,by omega⟩

theorem small_up [Finite D] {j n l k r : ℕ} (le : l ≤ r) {x} (h : S.small j n l k x) :
    S.small j n r k x := by
  obtain ⟨a,ha,ka⟩ := h
  exact ⟨a,S.cert_relax ha le_rfl le_rfl le,ka⟩

theorem small_right [Finite D] {j n l k r : ℕ} (ref : S.refines l r)
    {x y e} (h : S.small j n l k x) (g : S.cert j n l y e) : S.small j n r k (x*y) := by
  obtain ⟨a,ha,ka⟩ := h
  exact ⟨_,S.cert_mul ref ha g,(depthJ_left _ _).trans ka⟩

theorem small_left [Finite D] {j n l k r : ℕ} (ref : S.refines l r)
    {x y e} (g : S.cert j n l x e) (h : S.small j n l k y) : S.small j n r k (x*y) := by
  obtain ⟨a,ha,ka⟩ := h
  exact ⟨_,S.cert_mul ref g ha,(depthJ_right _ _).trans ka⟩

end Data
end Covering
