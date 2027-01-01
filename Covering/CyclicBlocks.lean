module

public import Covering.CyclicGame

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) {n k : ℕ} {r s : Row M} {F : Forests M}
  {x y : Word A} {D : Br M k}

/-- The synchronized sandwich for one fixed middle branch. -/
def sandwich (r : Row M) (k : ℕ) (D t : Br M k) :=
  ∃ a ∈ r.L k, ∃ c ∈ r.L k, ∃ u, mult k t u c ∧ mult k u a D

def block (n : ℕ) (r : Row M) (F : Forests M) (k : ℕ) (D : Br M k) (x : Word A) :=
  ∀ t, sandwich r k D t → small F k t → holds I b n k x t

theorem block_closed (n : ℕ) (r : Row M) (F : Forests M) (k) (D : Br M k) :
    IsClosed {x | block I b n r F k D x} :=
  closed_all fun t => closed_all fun _ => closed_all fun _ =>
    can_closed I b t (real_closed I b _ _)

theorem block_exists (hk : k < n) (law : factor n r r r) (w : good I b n r F x)
    (m : middleAt I b k (levelAt n k) D x) :
    ∃ z, good I b n r F z ∧ block I b n r F k D z := by
  obtain ⟨v,le,mid⟩ := m
  obtain ⟨e,he,hw,p⟩ := good_power I b (k := k) law w
  refine ⟨_,hw,?_⟩
  rintro t ⟨a,ha,c,hc,u,tc,ad⟩ ht
  obtain ⟨hu,sc⟩ := split_small ht tc
  have sa := (split_small hu ad).1
  have h : holds I b n k v D := (can_iff I b D).mpr
    ⟨v,(positive b A (levelAt n k)).compare.refl v,mid⟩
  exact (wordsFor b (levelAt n k) _).down (p v le)
    (combine I b tc (combine I b ad (he.2 k hk a ha sa) h) (he.2 k hk c hc sc))

theorem block_left (hk : k < n) (law : factor n r r r) (p : block I b n r F k D x)
    (q : good I b n r F y) : block I b n r F k D (x*y) := by
  rintro t ⟨a,ha,c,hc,u,tc,ad⟩ ht
  obtain ⟨l,hl,z,hz,split⟩ := law.2 k hk c hc
  obtain ⟨v,h,g⟩ := (branch_assoc k t u l z).mpr ⟨_,tc,split⟩
  obtain ⟨sv,sz⟩ := split_small ht h
  exact combine I b h (p v ⟨a,ha,l,hl,u,g,ad⟩ sv) (q.2 k hk z hz sz)

theorem block_right (hk : k < n) (law : factor n r r r) (p : good I b n r F x)
    (q : block I b n r F k D y) : block I b n r F k D (x*y) := by
  rintro t ⟨a,ha,c,hc,u,tc,ad⟩ ht
  obtain ⟨l,hl,z,hz,split⟩ := law.2 k hk a ha
  obtain ⟨v,h,g⟩ := (branch_assoc k u l z D).mp ⟨_,ad,split⟩
  obtain ⟨w,i,j⟩ := (branch_assoc k t l v c).mp ⟨_,tc,h⟩
  obtain ⟨sl,sw⟩ := split_small ht i
  exact combine I b i (p.2 k hk l hl sl) (q w ⟨z,hz,c,hc,v,j,g⟩ sw)

structure Insertion (n k : ℕ) (r s : Row M) (Z : Set (Br M k)) : Prop where
  idem : factor n r r r
  label : s.m=r.m
  grades : raiseAt r s k
  other : ∀ i < n, i ≠ k → s.L i ⊆ r.L i
  special : ∀ t ∈ s.L k, ∃ D ∈ Z, sandwich r k D t

theorem use_blocks (hk : k < n) {Z : Set (Br M k)} (ins : Insertion n k r s Z)
    (old : ∃ x, good I b n r F x)
    (one : ∀ D ∈ Z, small F k D →
      ∃ x, middleAt I b k (levelAt n k) D x ∧ good I b n r F x) :
    ∃ x, good I b n s F x := by
  classical
  let J := {D // D ∈ Z ∧ small F k D}
  let U := fun d : J => {x | block I b n r F k d.val x}
  have build (u : Finset J) : ∃ x ∈ {x | good I b n r F x}, ∀ d ∈ u, x ∈ U d := by
    induction u using Finset.induction_on with
    | empty =>
      obtain ⟨x,h⟩ := old
      exact ⟨x,h,by simp⟩
    | @insert d u _ ih =>
      obtain ⟨x,h,p⟩ := ih
      obtain ⟨y,m,w⟩ := one d.val d.property.1 d.property.2
      obtain ⟨z,g,t⟩ := block_exists I b hk ins.idem w m
      refine ⟨x*z,good_mul I b ins.idem h g,?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl|e
      · exact block_right I b hk ins.idem h t
      exact block_left I b hk ins.idem (p i e) g
  obtain ⟨x,h,m⟩ := compact_choice (good_closed I b n r F)
    (fun d : J => block_closed I b n r F k d.val) build
  change good I b n r F x at h
  refine ⟨x,h.1.trans ins.label.symm,?_⟩
  intro i hi t ht p
  by_cases e : i=k
  · subst i
    obtain ⟨D,hD,u⟩ := ins.special t ht
    have sm : small F k D := by
      obtain ⟨_,_,_,_,_,f,g⟩ := u
      exact (split_small (split_small p f).1 g).2
    exact m ⟨D,hD,sm⟩ t u p
  exact h.2 i hi t (ins.other i hi e ht) p

end
end Cyclic
end Covering
