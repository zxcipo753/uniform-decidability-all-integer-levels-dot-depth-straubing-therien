module

public import Covering.CyclicFrontier

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
  (D : Device (Req M n))
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000

abbrev Plan (M : Type) [Fintype M] [DecidableEq M] (K n : ℕ) := (layer M K n).Mask K
abbrev Code (M : Type) [Fintype M] [DecidableEq M] (K n : ℕ) := (layer M K n).B
abbrev View (M : Type) [Fintype M] [DecidableEq M] (K n : ℕ) := Branch n K (layer M K n)
abbrev Lang (s : Plan M K n) := (layer M K n).language K s


omit [Monoid M] in
theorem by_letter {i : ℕ} (p : ∀ x : Req M i, ∀ a ∈ (layer M K i).read x, within (cap K) i x)
    (s : Plan M K i) (t : Br M i) (h : t ∈ Lang s) : everywhere (within (cap K) i) t := by
  obtain ⟨a,_,ha⟩ := h
  have f := (template_start K (layer M K i).read t a).mp ha
  clear ha
  generalize a.val = u at f
  induction f with
  | skip _ _ ih => exact ih
  | hit m _ ih =>
    rw [everywhere_node]
    obtain ⟨b,_,h⟩ := m
    exact ⟨p _ b h,ih⟩

omit [Monoid M] in
theorem within_letters (x : Req M n) (a : Code M K n) (h : a ∈ (layer M K n).read x) :
    within (cap K) n x := by
  induction n with
  | zero => trivial
  | succ i ih =>
    rw [within]
    obtain ⟨p,q,r⟩ := (Device.read_step K (layer M K i) a x).mp h
    refine ⟨le_trans q.ge (Nat.le_of_lt_succ a.2.1.isLt),?_⟩
    let x2 : Br M i := x.2
    have hnode (w : Tree (Req M i)) :
        ∃ (y : Req M i) (l : List (Tree (Req M i))), w = .node y l := by
      cases w with | node y l => exact ⟨y,l,rfl⟩
    obtain ⟨y,l,e⟩ := hnode x2
    have root : within (cap K) i x2.root := ih _ _ p
    have r' : ∀ t ∈ x2.kids, t ∈ (layer M K i).language K a.2.2 := r
    change everywhere (within (cap K) i) x2
    rw [e] at root r' ⊢
    rw [everywhere_node]
    exact ⟨root,fun u hu => by_letter ih _ _ (r' u hu)⟩

def reads (s : Plan M K n) (v : View M K n) : Prop :=
  ∃ i ∈ s, i ∈ (layer M K n).runRoot K v.1.1 v.2.1

instance (s : Plan M K n) (v : View M K n) : Decidable (reads s v) := by
  unfold reads
  infer_instance

noncomputable abbrev obs (K : ℕ) (t : Br M n) := viewed n K (layer M K n) t

omit [Monoid M] in
theorem reads_obs (s : Plan M K n) (t : Br M n) : reads s (obs K t) ↔ t ∈ Lang s := by
  obtain ⟨x,l⟩ := t
  unfold reads
  change (∃ i ∈ s, i ∈ (layer M K n).runRoot K ((layer M K n).read x)
    ((layer M K n).children K l)) ↔ _
  rw [← Device.node]
  rfl

def allOn (s : Plan M K n) (P : Effects (View M K n) → Prop) :=
  ∀ a ∈ branches M K n, reads s a.1 → P a

instance (s : Plan M K n) (P : Effects (View M K n) → Prop) [DecidablePred P] :
    Decidable (allOn s P) := by unfold allOn; infer_instance

theorem allOn_iff (s : Plan M K n) (P : Effects (View M K n) → Prop) (Q : Br M n → Prop)
    (law : ∀ t v, (request M K n).trees.Accurate (obs K) t v → (P v ↔ Q t)) :
    allOn s P ↔ ∀ t ∈ Lang s, Q t := by
  have e := branches_exact M K n
  constructor
  · intro h t ht
    obtain ⟨v,hv,a⟩ := e.complete t (by_letter within_letters s t ht)
    exact (law _ _ a).mp (h v hv (a.1.symm ▸ (reads_obs s t).mpr ht))
  intro h v hv m
  obtain ⟨t,_,a⟩ := e.sound _ hv
  rw [a.1] at m
  exact (law _ _ a).mpr (h _ ((reads_obs _ _).mp m))

end Recognizer
end Cyclic
end Covering
