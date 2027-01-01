module

public import Covering.Forest

@[expose] public section
open Set
namespace Covering
variable {W B D : Type} [Monoid W] [TopologicalSpace W] [Monoid B] [Monoid D] [PartialOrder D]

namespace Data

variable (S : Data W B D) [Finite D]

def processed (j n d l k : ℕ) (x : W × B) (e : D) :=
  depthJ e ≤ k+1 ∧ (S.cert j d l x e ∨ Plus (S.small (j+1) n l k) x)

theorem processed_up {j n d l k r : ℕ} (le : l ≤ r) {x e} (h : S.processed j n d l k x e) :
    S.processed j n d r k x e := by
  refine ⟨h.1,?_⟩
  exact h.2.imp (fun hc => S.cert_relax hc le_rfl le_rfl le)
    fun hp => hp.map (fun _ => S.small_up le)

theorem processed_pair {j n d l k r : ℕ} (nd : n ≤ d) (lr : S.refines l r)
    {x y e f} (h : S.processed j n d l k x e) (g : S.processed j n d l k y f) :
    S.processed j n d r k (x*y) (e*f) := by
  refine ⟨(depthJ_left e f).trans h.1,?_⟩
  have adj {z a} (a' : S.cert j d l z a) : S.cert (j+1) n l z a :=
    S.cert_relax a' (Nat.le_succ _) nd le_rfl
  have lift {z} (q : Plus (S.small (j+1) n l k) z) :
      Plus (S.small (j+1) n r k) z := q.map fun _ => S.small_up lr.1
  rcases h.2 with hx|hx <;> rcases g.2 with hy|hy
  · exact Or.inl (S.cert_mul lr hx hy)
  · right
    cases hy with
    | one a => exact .one (S.small_left lr (adj hx) a)
    | cons a t => rw [← mul_assoc]; exact .cons (S.small_left lr (adj hx) a) (lift t)
  · right
    rcases hx.ends with a|⟨i,u,hi,hu,rfl⟩
    · exact .one (S.small_right lr a (adj hy))
    rw [mul_assoc]
    exact (lift hi).append (.one (S.small_right lr hu (adj hy)))
  exact Or.inr (lift (hx.append hy))

theorem processed_run {j n d l m r s t k : ℕ}
    (nd : n ≤ d) (dl : d ≤ l) (lm : S.refines l m) (mr : S.refines m r)
    (rs : S.refines r s) (st : S.refines s t)
    (control : ∀ c, S.approximate j n d c)
    {u x : W × B} {e : D} (ht : sameTag S.R d u (u*u)) (he : e*e=e)
    (h : Plus (fun y => sameTag S.R d u y ∧ S.processed j n d l k y e) x) :
    S.processed j n d t k x e := by
  have rk : depthJ e ≤ k+1 := by cases h with
    | one a => exact a.2.1
    | cons a _ => exact a.2.1
  have flat : Plus (fun y => S.run j d l u e y ∨ Plus (S.small (j+1) n r k) y) x := by
    apply h.map
    rintro y ⟨hy,_,old|new⟩
    · exact Or.inl ⟨hy,old⟩
    exact Or.inr (new.map fun _ => S.small_up (lm.1.trans mr.1))
  have p := pack_runs (D := S.small (j+1) n s k) (E := S.small (j+1) n t k)
    (fun _ => S.run_collapse dl lm mr control ht he rk)
    (fun _ => S.small_up rs.1) (fun _ => S.small_up st.1)
    (fun _ _ b c => S.small_right rs b (S.cert_relax c (Nat.le_succ _) nd le_rfl))
    (fun _ _ c b => S.small_left st (S.cert_relax c (Nat.le_succ _) nd rs.1) b) flat
  exact ⟨rk,p.imp_left fun g => S.cert_relax g le_rfl le_rfl (rs.1.trans st.1)⟩

variable [CompactSpace W] [FirstCountableTopology W] [ContinuousMul W]

omit [Finite D] in
theorem next (l : ℕ) : ∃ m, S.refines l m := S.R.uniform_split S.op l

theorem forest_control {j n d l k : ℕ} (nd : n ≤ d) (dl : d ≤ l)
    (control : ∀ c, S.approximate j n d c) (h : ℕ) :
    ∃ r, l ≤ r ∧ ∀ x e, forest S.R d (fun y a => S.cert j d l y a ∧ depthJ a ≤ k+1) h x e →
      S.processed j n d r k x e := by
  induction h with
  | zero => exact ⟨l,le_rfl,fun _ _ h => ⟨h.2,Or.inl h.1⟩⟩
  | succ h ih =>
    obtain ⟨a,la,ha⟩ := ih
    obtain ⟨m,am⟩ := S.next a
    obtain ⟨r,mr⟩ := S.next m
    obtain ⟨s,rs⟩ := S.next r
    obtain ⟨t,st⟩ := S.next s
    have mt := mr.1.trans (rs.1.trans st.1)
    have at' := am.1.trans mt
    refine ⟨t,la.trans at',?_⟩
    intro x e g
    rw [forest] at g
    rcases g with old|⟨u,v,b,c,hu,hv,rfl,rfl⟩|⟨u,ht,he,hg⟩
    · exact S.processed_up at' (ha _ _ old)
    · exact S.processed_up mt (S.processed_pair nd am (ha _ _ hu) (ha _ _ hv))
    exact S.processed_run nd (dl.trans la) am mr rs st control ht he
      (hg.map fun _ h => ⟨h.1,ha _ _ h.2⟩)

def uniform (k j n d : ℕ) :=
  n ≤ d ∧ ∀ l, d ≤ l → ∃ t, l ≤ t ∧ ∀ x, Plus (S.small j d l k) x →
    ∃ e, S.cert (j+k) n t x e

variable [Finite B] [T2Space W]

theorem ideal_induction (sim : Simon S.R B D) (k j n : ℕ) : ∃ d, S.uniform k j n d := by
  induction k generalizing j n with
  | zero =>
    refine ⟨n,le_rfl,fun l _ => ⟨l,le_rfl,?_⟩⟩
    intro x h
    cases h with
    | one a | cons a _ =>
      obtain ⟨e,_,he⟩ := a
      exact False.elim ((depthJ_pos e).not_ge he)
  | succ k ih =>
    obtain ⟨n',nn',nextStage⟩ := ih (j+1) n
    obtain ⟨d,nd,control⟩ := S.approx_control j n'
    refine ⟨d,nn'.trans nd,?_⟩
    intro l dl
    obtain ⟨h,hf⟩ := sim d (fun y e => S.cert j d l y e ∧ depthJ e ≤ k+1)
    obtain ⟨r,lr,hr⟩ := S.forest_control (k := k) nd dl control h
    obtain ⟨t,rt,ht⟩ := nextStage r (nd.trans (dl.trans lr))
    refine ⟨t,lr.trans rt,?_⟩
    intro x hx
    obtain ⟨e,he⟩ := hf x hx
    rcases (hr x e he).2 with ho|hp
    · exact ⟨e,S.cert_relax ho (by omega) (nn'.trans nd) rt⟩
    rw [show j+(k+1)=j+1+k by omega]
    exact ht x hp

end Data
end Covering
