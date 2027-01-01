module

public import Covering.GridRealization
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.Data.Finsupp.Lex

@[expose] public section
open Set
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {M X Y : Type}

/-- Highest index first. A path is a multiplicity function read at its
greatest differing entry. -/
structure Scale where
  T : Type
  ord : LinearOrder T
  wf : WellFoundedLT T

attribute [instance] Scale.ord Scale.wf

abbrev Bag (X : Type) := Colex (X →₀ ℕ)
abbrev Triple (X : Type) (n : ℕ) := Bag X ×ₗ (Lex (Fin n → ℕ) ×ₗ ℕ)

def scale : ℕ → Scale
  | 0 => ⟨ℕ,inferInstance,inferInstance⟩
  | n+1 => ⟨Triple (scale n).T n,inferInstance,inferInstance⟩

abbrev Br (M : Type) (n : ℕ) := Tree (Req M n)
abbrev Forests (M : Type) := ∀ k, List (Br M k)

def chip (x : X) : Bag X := toColex (Finsupp.single x 1)

theorem chip_pos [LinearOrder X] (x : X) : 0 < chip x := by
  apply Finsupp.Colex.lt_iff.mpr
  refine ⟨x,fun j h => ?_,?_⟩
  · change (0 : X →₀ ℕ) j = Finsupp.single x 1 j
    simp [h.ne']
  change (0 : X →₀ ℕ) x < Finsupp.single x 1 x
  simp

theorem replace_two [LinearOrder X] {x y z : X} (h : x < z) (k : y < z) :
    chip x + chip y < chip z := by
  apply Finsupp.Colex.lt_iff.mpr
  refine ⟨z,fun j l => ?_,?_⟩
  · change (Finsupp.single x 1 + Finsupp.single y 1 : X →₀ ℕ) j = Finsupp.single z 1 j
    simp [(h.trans l).ne',(k.trans l).ne',l.ne']
  change (Finsupp.single x 1 + Finsupp.single y 1 : X →₀ ℕ) z < Finsupp.single z 1 z
  simp [h.ne',k.ne']

def peak [LinearOrder Y] [OrderBot Y] (f : X → Y) (l : List X) : Y := by
  classical
  exact l.toFinset.sup f

theorem peak_le [LinearOrder Y] [OrderBot Y] {f : X → Y} {l : List X} {y : Y} :
    peak f l ≤ y ↔ ∀ x ∈ l, f x ≤ y := by
  classical
  simp only [peak,Finset.sup_le_iff,List.mem_toFinset]

theorem in_peak [LinearOrder Y] [OrderBot Y] (f : X → Y) {l : List X} {x} (h : x ∈ l) :
    f x ≤ peak f l := peak_le.mp le_rfl x h

theorem peak_map [LinearOrder Y] [OrderBot Y] {Z : Type} {f : X → Y} {l : List Z}
    {a b : Z → X} (h : ∀ t ∈ l, f (a t) ≤ f (b t)) :
    peak f (l.map a) ≤ peak f (l.map b) := by
  apply peak_le.mpr
  intro x hx
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
  exact (h t ht).trans (in_peak f (List.mem_map.mpr ⟨_,ht,rfl⟩))

theorem peak_id [LinearOrder Y] [OrderBot Y] (f : X → Y) (l : List X) :
    peak id (l.map f) = peak f l := by
  apply le_antisymm
  · apply peak_le.mpr
    intro _ h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
    exact in_peak _ hx
  exact peak_le.mpr fun x hx => in_peak id (List.mem_map.mpr ⟨_,hx,rfl⟩)

def pathMax [LinearOrder Y] (f : X → Y) (t : Tree X) : Bag Y :=
  match (), (), (), t with
  | (), (), (), .node a l => chip (f a) + peak id (l.map (pathMax f))

theorem pathMax_node [LinearOrder Y] (f : X → Y) (a : X) (l : List (Tree X)) :
    pathMax f (.node a l) = chip (f a) + peak id (l.map (pathMax f)) := by conv_lhs => unfold pathMax

def largest (f : X → ℕ) (t : Tree X) : ℕ :=
  match (), (), (), (), t with
  | (), (), (), (), .node a l => max (f a) (peak id (l.map (largest f)))

theorem largest_node (f : X → ℕ) (a : X) (l : List (Tree X)) :
    largest f (.node a l) = max (f a) (peak id (l.map (largest f))) := by conv_lhs => unfold largest

theorem path_node [LinearOrder Y] (f : X → Y) (t : Tree X) :
    pathMax f t = chip (f t.root) + peak (pathMax f) t.kids := by
  cases t; rw [pathMax_node,peak_id]; rfl

theorem large_node (f : X → ℕ) (t : Tree X) :
    largest f t = max (f t.root) (peak (largest f) t.kids) := by
  cases t; rw [largest_node,peak_id]; rfl

theorem sync_path [LinearOrder Y] {p : X → X → Prop} (f : X → Y)
    (h : ∀ a b, p a b → f a ≤ f b) {t u} (e : Sync p t u) : pathMax f t ≤ pathMax f u := by
  induction e with
  | node m l _ ih =>
    rw [pathMax_node,pathMax_node,peak_id,peak_id]
    exact add_le_add (Finsupp.Colex.single_le_iff.mpr (h _ _ m)) (peak_map ih)

def high (i : ℕ) : (n : ℕ) → Req M n → ℕ :=
  Nat.rec (fun _ => 0) fun n rec r => if i=n then r.1 else largest rec r.2

theorem high_succ (i n : ℕ) (r : Req M (n+1)) :
    high i (n+1) r = if i=n then r.1 else largest (high i n) r.2 := rfl

def rank : (n : ℕ) → Req M n → (scale n).T
  | 0, _ => (0 : ℕ)
  | n+1, r => toLex (pathMax (rank n) r.2,
      toLex (toLex (fun i : Fin n => largest (high i.val n) r.2),r.1))

theorem rank_lt {n} {r s : Req M (n+1)}
    (h : pathMax (rank n) r.2 < pathMax (rank n) s.2) : rank (n+1) r < rank (n+1) s := by
  rw [rank,rank]
  exact Prod.Lex.left _ _ h

theorem rank_le {n} {r s : Req M (n+1)}
    (h : pathMax (rank n) r.2 ≤ pathMax (rank n) s.2)
    (k : toLex (toLex (fun i : Fin n => largest (high i.val n) r.2),r.1) ≤
         toLex (toLex (fun i : Fin n => largest (high i.val n) s.2),s.1)) :
    rank (n+1) r ≤ rank (n+1) s := by
  rw [rank,rank]
  exact Prod.Lex.le_iff.mpr (h.lt_or_eq.imp_right (fun e => ⟨e,k⟩))

/-- The full comparison in Section 2.2. Equal earlier maxima do not
require equality at every earlier occurrence. -/
def change : (n : ℕ) → Req M n → Req M n → Prop :=
  Nat.rec (fun a b => a=b) fun n rec a b => Sync rec a.2 b.2 ∧
    ((a.2=b.2 ∧ a.1 ≤ b.1) ∨
      toLex (fun i : Fin n => largest (high i.val n) a.2) <
      toLex (fun i : Fin n => largest (high i.val n) b.2))

theorem change_succ (n : ℕ) (a b : Req M (n+1)) :
    change (n+1) a b = (Sync (change n) a.2 b.2 ∧
      ((a.2=b.2 ∧ a.1 ≤ b.1) ∨
        toLex (fun i : Fin n => largest (high i.val n) a.2) <
        toLex (fun i : Fin n => largest (high i.val n) b.2))) := rfl

theorem change_le (n) (a b : Req M n) (h : change n a b) : rank n a ≤ rank n b := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [change_succ] at h
    apply rank_le (sync_path _ ih h.1)
    rcases h.2 with ⟨e,k⟩|lt
    · rw [e]; exact Prod.Lex.le_iff.mpr (.inr ⟨rfl,k⟩)
    exact le_of_lt (Prod.Lex.left _ _ lt)

theorem lose_root {n} (r : Req M (n+1)) {t : Br M n} (h : t ∈ r.2.kids) (g : ℕ) :
    rank (n+1) (g,t) < rank (n+1) r := by
  apply rank_lt
  let r2 : Br M n := r.2
  change pathMax (rank n) t < pathMax (rank n) r2
  rw [path_node (rank n) r2]
  exact (in_peak _ (show t ∈ r2.kids from h)).trans_lt (lt_add_of_pos_left _ (chip_pos _))

end
end Cyclic
end Covering
