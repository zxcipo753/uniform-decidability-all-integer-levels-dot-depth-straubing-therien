module

public import Covering.Obstructions
public import Covering.TreeCode

@[expose] public section
open Set
namespace Covering
namespace Rooted
variable {X C Y : Type}

abbrev Mark (C : Type) := {m : Set C // m.Nonempty}

def dom [Preorder C] (a b : Mark C) := ∀ i ∈ a.val, ∃ j ∈ b.val, i ≤ j

instance [Preorder C] : IsPreorder (Mark C) dom where
  refl _ i m := ⟨i,m,le_rfl⟩
  trans _ _ _ h k i hi := by
    obtain ⟨j,hj,le⟩ := h i hi
    obtain ⟨l,hl,le'⟩ := k j hj
    exact ⟨l,hl,le.trans le'⟩

variable [PartialOrder X] (A : X → Mark C)

def model : Frame X (Mark C) :=
  preorderFrame X (Mark C) fun x m => m.val ⊆ (A x).val

def theta (c : X) := {t | (model A).above c t}

def atClass (c : X) : Tree (Mark C) → Prop
  | .node m l => m = A c ∧ ∀ t ∈ l, (model A).above c t

variable [Preorder C] (down : ∀ x a b, a ∈ (A x).val → b ≤ a → b ∈ (A x).val)
include down in
theorem weakens : (model A).Weakening dom := by
  intro x a b m h i hi
  obtain ⟨j,hj,e⟩ := h i hi
  exact down x j i (m hj) e

theorem finite_basis [Finite C] (c : X) : ∃ B, forbiddenBasis dom (theta A c) B :=
  basis_exists (Finite.wellQuasiOrdered _) _

variable [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (cl : IsClosed {p : X × X | p.1 ≤ p.2}) (ha : ∀ a, IsClosed {x | a ∈ (A x).val})

omit [Preorder C] [T2Space X] [CompactSpace X] [PartialOrder X] in
include ha in
theorem mark_closed (m : Mark C) : IsClosed {x | m.val ⊆ (A x).val} :=
  closed_all fun a => closed_all fun _ => ha a

variable (G : Frame Y (Mark C)) (inh : ∀ p, ∃ a, G.allows p a)
include inh in
def unionMark (inh : ∀ p, ∃ a, G.allows p a) (s : Y) : Mark C :=
  ⟨⋃ a ∈ {a | G.allows s a}, a.val,by
    obtain ⟨a,h⟩ := inh s
    obtain ⟨i,hi⟩ := a.property
    exact ⟨i,mem_iUnion₂.mpr ⟨a,h,hi⟩⟩⟩

omit [Preorder C] in
include cl ha inh in
theorem merge {x : X} {s : Y} (h : G.rich (model A) s x) (t : Tree Y)
    (ht : increasing G s t) :
    (model A).above x (Codes.liftTree (unionMark G inh) t) := by
  let R : Comparison X := ⟨(· ≤ ·),le_refl,le_trans,cl⟩
  have cc : ∀ a, IsClosed {x | (model A).allows x a} := mark_closed A ha
  revert x s
  apply Tree.pieces_induction (P := fun u => ∀ {x : X} {s : Y}, G.rich (model A) s x →
    increasing G s u → (model A).above x (Codes.liftTree (unionMark G inh) u)) t
  intro p l _ ih x s hx ht
  rw [increasing] at ht
  obtain ⟨y,hy,hxy,maxi⟩ := R.maximal_above
    (G.rich_closed (model A) cl cc p) (G.rich_down (model A) hx ht.1)
  rw [Codes.liftTree,Frame.above]
  refine ⟨y,hxy,?_,?_⟩
  · intro i hi
    obtain ⟨a,hp,hmem⟩ := mem_iUnion₂.mp hi
    obtain ⟨z,hz,ok,rich⟩ := G.extend_rich (model A) cl cc hy hp
    have eq : y=z := le_antisymm hz (maxi z rich hz)
    subst z
    exact ok hmem
  intro w hw
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
  exact ih _ hu hy (ht.2 u hu)

include down cl ha in
theorem specified_root (c : X) {B} (basis : forbiddenBasis dom (theta A c) B) :
    ∃ T, atClass A c T ∧ T.root = A c ∧ theta A c = {u | Weak dom u T} ∧
      vertices T ≤ 2 ^ 2 ^ (piecesOf B).ncard := by
  classical
  have hw : (model A).Weakening dom := weakens A down
  obtain ⟨Z,fz,H,s,card,ok,anti,exactness⟩ :=
    Frame.pointed_frame (model A) c (fun y => ⟨A y,Subset.rfl⟩) hw basis
  let t := unroll H (Fintype.card Z) s
  let u := Codes.liftTree (unionMark H ok) t
  let T := Tree.node (A c) [u]
  have real : (model A).above c u := merge A cl ha H ok
    (fun _ h => (exactness _).mpr h) t (unroll_inc _ _ (H.refl s))
  have child : ∀ v ∈ [u], (model A).above c v := by simpa using real
  have whole : (model A).above c T := by
    rw [show T = .node (A c) [u] from rfl,Frame.above]
    exact ⟨c,le_rfl,Subset.rfl,child⟩
  refine ⟨T,by rw [show T = .node (A c) [u] from rfl,atClass]; exact ⟨rfl,child⟩,rfl,?_,?_⟩
  · ext v
    constructor
    · intro h
      have w : Weak (fun a z => H.allows z a) v t :=
        H.unroll_dominates anti v s ((exactness v).mp h) _ (Finset.card_le_univ _)
      have lab : Weak (fun z m => ∀ a, H.allows z a → dom a m) t u := by
        unfold u
        apply Tree.pieces_induction (P := fun r =>
          Weak (fun z m => ∀ a, H.allows z a → dom a m) r (Codes.liftTree (unionMark H ok) r)) t
        intro z l _ ih
        rw [Codes.liftTree]
        exact .hit (fun a ha i hi => ⟨i,mem_iUnion₂.mpr ⟨a,ha,hi⟩,le_rfl⟩)
          (fun q hq => .skip (List.mem_map.mpr ⟨q,hq,rfl⟩) (ih q hq))
      exact Weak.skip List.mem_cons_self (Weak.compose (p := dom)
        (r := fun a z => H.allows z a) (s := fun z m => ∀ a, H.allows z a → dom a m)
        (fun h k => k _ h) w lab)
    intro h
    exact Weak.transport (model A) (model A) (fun k => k) (fun a b => hw b a) h whole
  simp only [T,u,vertices_node,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Codes.tree_size]
  exact (H.unroll_fits _ _).trans (Nat.pow_le_pow_right (by decide) card)

end Rooted
end Covering
