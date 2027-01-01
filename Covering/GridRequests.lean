module

public import Covering.GridPrune

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Presentation

/-- n is the number of available edge indices. A new grade occurs only at
the root of the new skeleton. Its children carry no copy of that grade. -/
def Req (M : Type) : ℕ → Type :=
  Nat.rec.{2} M fun _ prev => ℕ × Tree prev

variable {A M : Type} [Monoid M] [Finite M]

def within (β : Sizes) : (n : ℕ) → Req M n → Prop
  | 0, _ => True
  | n+1, r => r.1 ≤ β n ∧ everywhere (within β n) r.2

def serves (w c : Sizes) : (n : ℕ) → Col (sorts M w c n) → Req M n → Prop
  | 0, a, r => a.data=r
  | n+1, a, r => a.tag.2.val=r.1 ∧ serves w c n ⟨a.tag.1,a.data.1⟩ r.2.root ∧
      ∀ t ∈ r.2.kids, allowed (serves w c n) a.data.2 t

def linked {n} (i : ℕ) (r : Req M n) (l : List (Tree (Req M n))) : Req M (n+1) :=
  (i,Tree.node r l)

variable {w c d : Sizes} {n : ℕ}

theorem serves_mono (n : ℕ) {a b : Col (sorts M w c n)} (m : a ≤ b)
    {r} (h : serves w c n a r) : serves w c n b r := by
  induction n with
  | zero => exact (Eq.symm m.2).trans h
  | succ n ih =>
    rw [serves] at h ⊢
    exact ⟨(congrArg (fun v => v.2.val) m.1).symm.trans h.1,
      ih ⟨congrArg Prod.fst m.1,m.2.1⟩ h.2.1,
      fun t ht => allowed_mono m.2.2 (h.2.2 t ht)⟩

theorem raise_req (q : c ≤ d) (n : ℕ) (a : Col (sorts M w c n)) (r)
    (h : serves w c n a r) : serves w d n ((link M le_rfl q n).liftCol a) r := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [serves] at h ⊢
    exact ⟨h.1,ih _ _ h.2.1,fun t ht =>
      (link M (le_refl w) q n).widen _ _ ih (h.2.2 t ht)⟩

theorem narrow_req (β : Sizes) (q : c ≤ d) (small : ∀ i, min (β i) (d i) ≤ c i)
    (n : ℕ) (r) (b : Col (sorts M w d n)) (ok : within β n r) (h : serves w d n b r) :
    ∃ a, (link M (le_refl w) q n).liftCol a ≤ b ∧ serves w c n a r := by
  induction n with
  | zero => exact ⟨b,le_rfl,h⟩
  | succ n ih =>
    rw [serves] at h
    rw [within] at ok
    have cut : within β n r.2.root ∧ ∀ t ∈ r.2.kids, everywhere (within β n) t := by
      have hev (t : Tree (Req M n)) (hz : everywhere (within β n) t) :
          within β n t.root ∧ ∀ s ∈ t.kids, everywhere (within β n) s := by
        cases t with
        | node a l =>
          rw [everywhere_node] at hz
          exact hz
      exact hev r.2 ok.2
    obtain ⟨a,m,k⟩ := ih _ ⟨b.tag.1,b.data.1⟩ cut.1 h.2.1
    have le := (le_min ok.1 (h.1 ▸ Nat.le_of_lt_succ b.tag.2.isLt)).trans (small n)
    let i : Fin (c n+1) := ⟨r.1,Nat.lt_succ_of_le le⟩
    let f := link M (le_refl w) q n
    let E := f.small (w n) b.data.2
    refine ⟨⟨(a.tag,i),(a.data,E)⟩,⟨Prod.ext m.1 (Fin.ext h.1.symm),m.2,
      (f.adjD le_rfl E b.data.2).mpr le_rfl⟩,?_⟩
    rw [serves]
    exact ⟨rfl,k,fun t ht => f.narrow _ _ _ ih (cut.2 t ht) (h.2.2 t ht)⟩

variable [Finite A] (I : Input A M) (b : Basis)

def supported (w c : Sizes) (n j : ℕ) (x : Word A) (r : Req M n) :=
  ∃ a, (eval I b w c n j).holds x a ∧ serves w c n a r

def branch (w c : Sizes) (n j : ℕ) (x : Word A) (t : Tree (Req M n)) :=
  allowed (serves w c n) (piAt I b w c n j x) t

theorem change_req (q : c ≤ d) (j) {x : Word A} {r : Req M n} (ok : within c n r) :
    supported I b w c n j x r ↔ supported I b w d n j x r := by
  constructor
  · rintro ⟨a,h,m⟩
    exact ⟨_,(lift_truth I b le_rfl q n j x a).mp h,raise_req q n a r m⟩
  rintro ⟨a,h,m⟩
  obtain ⟨u,e,k⟩ := narrow_req c q (fun _ => min_le_left _ _) n r a ok m
  exact ⟨u,(lift_truth I b le_rfl q n j x u).mpr ((eval I b w d n j).lower h e),k⟩

theorem change_branch (q : c ≤ d) (j) {x : Word A} {t : Tree (Req M n)}
    (ok : everywhere (within c n) t) :
    branch I b w c n j x t ↔ branch I b w d n j x t := by
  let f := link M (le_refl w) q n
  have e : piAt I b w c n j x = f.small (w n) (piAt I b w d n j x) :=
    profile_restrict I b le_rfl q n j x
  unfold branch
  rw [e]
  constructor
  · intro m
    exact allowed_mono ((f.adjD le_rfl _ _).mpr le_rfl) (f.widen _ _ (raise_req q n) m)
  exact f.narrow _ _ _ (narrow_req c q (fun _ => min_le_left _ _) n) ok

end Grid
end Covering
