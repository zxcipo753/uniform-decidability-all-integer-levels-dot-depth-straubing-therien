module

public import Covering.GridCoherence

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free

/-- Coordinates are indexed by the number of levels strictly above them.
Only the first n entries are read at depth n. -/
abbrev Sizes := ℕ → ℕ

variable {A : Type} [Finite A] (M : Type) [Monoid M] [Finite M]

def sorts (w c : Sizes) : ℕ → Sorts
  | 0 => top M
  | n+1 => next (sorts w c n) (w n) (c n)

def link {w v c d : Sizes} (p : w ≤ v) (q : c ≤ d) : (n : ℕ) →
    Link (sorts M w c n) (sorts M v d n)
  | 0 => {
      grade := id
      inj := Function.injective_id
      project := MonoidHom.id _
      up := id
      adj := fun _ _ => Iff.rfl
      inv := fun _ => rfl }
  | n+1 => (link p q n).extend (p n) (q n)

variable {M} (I : Input A M) (b : Basis)

/-- An offset j means that the lowest positive class present is P_(j+1). -/
noncomputable def eval (w c : Sizes) : (n j : ℕ) → Truth A (sorts M w c n)
  | 0, _ => initial I
  | n+1, j => (eval w c n (j+1)).step (positive b A j).compare
    (all_laws b j) (w n) (c n)

noncomputable def piAt (w c : Sizes) (n j : ℕ) :=
  (eval I b w c n (j+1)).profile (positive b A j).compare (w n)

variable {w v c d : Sizes}

theorem all_related (p : w ≤ v) (q : c ≤ d) (n j : ℕ) :
    related (link M p q n) (eval I b w c n j) (eval I b v d n j) := by
  induction n generalizing j with
  | zero =>
    intro g x a
    exact ⟨fun h => ⟨a,h,le_rfl⟩,fun ⟨_,h,k⟩ => (initial I).down g h k⟩
  | succ n ih =>
    exact Link.step_related _ (all_laws b j) (ih (j+1)) (p n) (q n)

theorem profile_restrict (p : w ≤ v) (q : c ≤ d) (n j : ℕ) (x : Word A) :
    piAt I b w c n j x = (link M p q n).homD (p n) (piAt I b v d n j x) :=
  Link.profile _ (all_related I b p q n (j+1)) _ x

theorem lift_truth (p : w ≤ v) (q : c ≤ d) (n j : ℕ) (x : Word A) (a) :
    (eval I b w c n j).holds x a ↔
    (eval I b v d n j).holds x ((link M p q n).liftCol a) :=
  Link.truth_lift (all_related I b p q n j) x a

theorem exact_image (p : w ≤ v) (q : c ≤ d) (n j : ℕ) (x : Word A) (g a) :
    let f := link M p q n
    (eval I b w c n j).holds x ⟨g,a⟩ ↔
    ∃ y, (eval I b v d n j).holds x ⟨f.grade g,y⟩ ∧ f.project y=a := by
  let f := link M p q n
  constructor
  · intro h
    exact ⟨_,(lift_truth I b p q n j x ⟨g,a⟩).mp h,f.inv a⟩
  rintro ⟨y,k,e⟩
  exact (Link.hull (all_related I b p q n j) _ _ _).mpr ⟨_,k,e.ge⟩

theorem exact_generators (p : w ≤ v) (q : c ≤ d) (n j : ℕ) (x : Word A) (g a) :
    let f := link M p q n
    (eval I b w c n j).F g x a ↔
    ∃ y, (eval I b v d n j).F (f.grade g) x y ∧ f.project y=a := by
  let f := link M p q n
  rw [all_related I b p q n j g x a]
  constructor
  · rintro ⟨y,k,e⟩
    exact ⟨f.up a,(eval I b v d n j).down _ k ((f.adj _ _).mpr e),f.inv a⟩
  rintro ⟨y,k,e⟩
  exact ⟨y,k,e.ge⟩

theorem all_profiles (w c : Sizes) (n j : ℕ) (x y : Word A) :
    piAt I b w c n j (x*y) = piAt I b w c n j x * piAt I b w c n j y :=
  (eval I b w c n (j+1)).multiplicative _ (all_laws b j) _ x y

theorem all_slices (w c : Sizes) (n j : ℕ) (g : (sorts M w c n).V) :
    let U := eval I b w c n j
    ClosedTable (fun x a => U.holds x ⟨g,a⟩) ∧
    ∀ x a, U.holds x ⟨g,a⟩ → splits (fun y e => U.holds y ⟨g,e⟩) x a :=
  ⟨generated_table ((eval I b w c n j).F g),fun _ _ h => generated_cuts ((eval I b w c n j).F g) (sorts M w c n).mono
    ((eval I b w c n j).cuts g) h⟩

theorem all_attachments (w c : Sizes) (n j : ℕ) (x : Word A)
    (a : Col (sorts M w c n)) (h : (eval I b w c n (j+1)).holds x a)
    (i : Fin (c n + 1)) (k : Nat.card (D (sorts M w c n) (w n)) ≤ i.val) :
    (eval I b w c (n+1) j).holds x ⟨(a.tag,i),(a.data,piAt I b w c n j x)⟩ :=
  (eval I b w c n (j+1)).attach _ (all_laws b j) _ i x _ h k

def label (M : Type) [Monoid M] [Finite M] (w c : Sizes) : (n : ℕ) → (sorts M w c n).B → M
  | 0, a => a
  | n+1, a => label M w c n a.1

theorem true_label (w c : Sizes) (n j : ℕ) (x : Word A) (a : Col (sorts M w c n))
    (h : (eval I b w c n j).holds x a) : I.μ x = label M w c n a.data := by
  induction n generalizing j with
  | zero => exact (start_graph I x a.data).mp h
  | succ n ih =>
    have t := (eval I b w c n (j+1)).project_step _ (all_laws b j)
      a.tag.1 a.tag.2 x a.data.1 a.data.2 h
    exact ih (j+1) ⟨a.tag.1,a.data.1⟩ t.1

end Grid
end Covering
