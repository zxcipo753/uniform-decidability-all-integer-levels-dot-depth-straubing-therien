module

public import Covering.CyclicWords

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) {n k : ℕ} {r s : Row M} {F : Forests M}
  {x y : Word A}

def good (n : ℕ) (r : Row M) (F : Forests M) (x : Word A) :=
  I.μ x=r.m ∧ ∀ i < n, ∀ t ∈ r.L i, small F i t → holds I b n i x t

theorem good_closed (n : ℕ) (r : Row M) (F : Forests M) :
    IsClosed {x | good I b n r F x} := by
  exact (I.fiber r.m).isClosed.inter (closed_all fun _ => closed_all fun _ =>
    closed_all fun t => closed_all fun _ => closed_all fun _ =>
      can_closed I b t (real_closed I b _ _))

theorem good_load (h : good I b n r F x) (v : valid r F n) :
    Grid.realizes I b n 0 x (load r F n) :=
  (load_iff I b r F n 0 rfl).mpr ⟨h.1,fun i hi t ht => h.2 i hi t (v i hi t ht) (small_mem ht)⟩

omit [Monoid M] [Finite M] in
theorem finite_load (n : ℕ) (r : Row M) (F : Forests M)
    (u : Finset {a : Σ i, Br M i // a.1 < n ∧ a.2 ∈ r.L a.1 ∧ small F a.1 a.2}) :
    ∃ G, valid r G n ∧ inside G F n ∧ ∀ a ∈ u, a.val.2 ∈ G a.val.1 := by
  classical
  let S (i) := {t : Br M i | ∃ a ∈ u, a.val = ⟨i,t⟩}
  have fin (i) : (S i).Finite := by
    let f := fun t : Br M i => (⟨i,t⟩ : Σ k, Br M k)
    apply Set.Finite.of_finite_image (f := f) _ (show Function.Injective f from by
      intro t v e; simpa [f] using e).injOn
    exact ((u.finite_toSet).image Subtype.val).subset (by
      rintro _ ⟨t,⟨a,ha,e⟩,rfl⟩
      exact ⟨a,ha,e⟩)
  let G := fun i => (fin i).toFinset.toList
  have iffG (i t) : t ∈ G i ↔ t ∈ S i := by simp [G]
  have prop (i t) (h : t ∈ G i) : t ∈ r.L i ∧ small F i t := by
    obtain ⟨a,_,e⟩ := (iffG i t).mp h
    have H := a.property
    rw [e] at H
    exact H.2
  exact ⟨G,fun i _ t h => (prop i t h).1,fun i _ t h => (prop i t h).2,
    fun a ha => (iffG _ _).mpr ⟨a,ha,rfl⟩⟩

/-- Compactness serves all permitted copies with a single root, also
when that root must satisfy an extra closed condition from a middle tree. -/
theorem common {P : Word A → Prop} (cl : IsClosed {x | P x})
    (h : ∀ G, valid r G n → inside G F n → ∃ x, P x ∧ Grid.realizes I b n 0 x (load r G n)) :
    ∃ x, P x ∧ good I b n r F x := by
  let D := {a : Σ i, Br M i // a.1 < n ∧ a.2 ∈ r.L a.1 ∧ small F a.1 a.2}
  let U := fun a : D => {x | holds I b n a.val.1 x a.val.2}
  have closed (a : D) : IsClosed (U a) :=
    can_closed I b _ (real_closed I b _ _)
  have cover (u : Finset D) : ∃ x ∈ {x | P x} ∩ {x | I.μ x=r.m}, ∀ a ∈ u, x ∈ U a := by
    obtain ⟨G,hG,g,k⟩ := finite_load n r F u
    obtain ⟨x,hx,m⟩ := h G hG g
    obtain ⟨e,w⟩ := (load_iff I b r G n 0 rfl).mp m
    exact ⟨x,⟨hx,e⟩,fun a ha => w _ a.property.1 _ (k a ha)⟩
  obtain ⟨x,⟨hx,e⟩,k⟩ := compact_choice (cl.inter (I.fiber r.m).isClosed) closed cover
  exact ⟨x,hx,e,fun i hi t ht m => k ⟨⟨i,t⟩,hi,ht,m⟩⟩

def factor (n : ℕ) (s r q : Row M) :=
  s.m=r.m*q.m ∧ ∀ i < n, ∀ t ∈ s.L i, ∃ u ∈ r.L i, ∃ v ∈ q.L i, mult i t u v

theorem good_mul {q : Row M} (law : factor n s r q)
    (a : good I b n r F x) (d : good I b n q F y) : good I b n s F (x*y) := by
  refine ⟨by rw [I.mul,a.1,d.1,law.1],?_⟩
  intro i hi t ht p
  obtain ⟨u,hu,v,hv,m⟩ := law.2 i hi t ht
  obtain ⟨e,f⟩ := split_small p m
  exact combine I b m (a.2 i hi u hu e) (d.2 i hi v hv f)

theorem good_power (law : factor n r r r) (h : good I b n r F x) :
    ∃ e, good I b n r F e ∧ good I b n r F (e*x) ∧
      ∀ v, (prior b A (levelAt n k)).rel v x →
        (positive b A (levelAt n k)).compare.rel (e*x) (e*v*e) := by
  obtain ⟨e,_,lim,p⟩ := insertion_law b (levelAt n k) x
  have he : good I b n r F e := (good_closed I b n r F).mem_of_tendsto lim
    (Eventually.of_forall fun t => Setting.pow_mem h (fun _ _ => good_mul I b law)
      _ (Nat.factorial_pos t))
  exact ⟨e,he,good_mul I b law he h,p⟩

/-- The middle root and the old root in the side test. -/
def middleAt (k j : ℕ) (D : Br M k) (x : Word A) :=
  ∃ y, (prior b A j).rel y x ∧ here I b k j y D

theorem middle_closed (k j : ℕ) (D : Br M k) : IsClosed {x | middleAt I b k j D x} := by
  apply closed_some
  exact ((prior b A j).closed_rel continuous_snd continuous_fst).inter
    (((real_closed I b k (j+1) D.root).inter (closed_all fun t => closed_all fun _ =>
      can_closed I b t (real_closed I b k (j+1)))).preimage continuous_snd)

theorem restore {l j} {D : Br M k} {a z : Req M (k+2+l)}
    (join : joinAt k D l a z) (h : Grid.realizes I b (k+2+l) j y a) :
    ∃ x, (positive b A (j+l)).compare.rel y x ∧ here I b k (j+l+1) y D ∧
      Grid.realizes I b (k+2+l) j x z := by
  induction l generalizing j with
  | zero =>
    obtain ⟨g,e⟩ := join
    change here I b (k+1) j y a.2 at h
    erw [e] at h
    obtain ⟨x,m,q⟩ := (can_iff I b (k := k+1) z.2).mp (h.2 _ List.mem_cons_self)
    exact ⟨x,m,h.1,q⟩
  | succ l ih =>
    rw [joinAt] at join
    change here I b (k+2+l) j y a.2 at h
    obtain ⟨x,m,p,q⟩ := ih join.1 h.1
    rw [show j+(l+1)=j+1+l by omega]
    refine ⟨x,m,p,?_⟩
    change here I b (k+2+l) j x z.2
    refine ⟨q,?_⟩
    rw [show j+1+l=j+l+1 by omega] at m
    have rev := (below_same b (Nat.le_add_right j l) (previous m)).2
    intro t ht
    have ex {u v : List (Br M (k+2+l))} (e : List.Forall₂ (Sync (change (k+2+l))) u v)
        (ht : t ∈ v) : ∃ s ∈ u, Sync (change (k+2+l)) s t := by
      induction e with
      | nil => contradiction
      | cons e _ ih =>
        rcases List.mem_cons.mp ht with rfl|m
        · exact ⟨_,List.mem_cons_self,e⟩
        obtain ⟨s,hs,d⟩ := ih m
        exact ⟨s,List.mem_cons_of_mem _ hs,d⟩
    obtain ⟨s,hs,sy⟩ := ex join.2 ht
    exact (wordsFor b j _).down rev (can_change I b sy
      (fun e a => real_change I b _ _ e a) (h.2 _ hs))

end
end Cyclic
end Covering
