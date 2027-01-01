module

public import Covering.CyclicOperators

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000


structure Book (M : Type) [Fintype M] [DecidableEq M] (K : ℕ) where
  m : M
  g : ℕ → Fin (K+1)
  L : (i : ℕ) → Plan M K i

namespace Book
variable (s : Book M K)
def row : Row M := ⟨s.m,fun i => (s.g i).val,fun i => Lang (s.L i)⟩

def pack : (n : ℕ) → Code M K n
  | 0 => s.m
  | n+1 => (pack n,s.g n,s.L n)

def blank (m : M) : Book M K := ⟨m,fun _ => 0,fun _ => ∅⟩

def put (n : ℕ) (j : Fin (K+1)) (p : Plan M K n) : Book M K :=
  ⟨s.m,Function.update s.g n j,Function.update s.L n p⟩

def read : (n : ℕ) → Code M K n → Book M K
  | 0, a => blank a
  | n+1, a => (read n a.1).put n a.2.1 a.2.2

omit [Monoid M]
theorem put_row (j : Fin (K+1)) (p : Plan M K n) :
    (s.put n j p).row = Cyclic.push s.row n j.val (Lang p) := by
  unfold row put Cyclic.push
  dsimp
  congr 1
  · funext i
    by_cases e : i=n
    · subst i; simp
    simp [e]
  funext i
  by_cases e : i=n
  · subst i; simp
  simp [e]

theorem pack_spec (n : ℕ) (t : Req M n) :
    s.pack n ∈ (layer M K n).read t ↔ supports s.row n t := by
  induction n with
  | zero =>
    change s.m ∈ ({t} : Finset M) ↔ _
    refine (Finset.mem_singleton (a := (show M from t))).trans ?_
    exact ⟨fun h => ⟨fun _ => [],fun _ e => False.elim (Nat.not_lt_zero _ e),h⟩,
      fun ⟨_,_,h⟩ => h⟩
  | succ i ih =>
    rw [pack]
    refine (Device.read_step K (layer M K i) _ t).trans ?_
    let t2 : Br M i := t.2
    change s.pack i ∈ (layer M K i).read t2.root ∧ s.row.g i=t.1 ∧
      (∀ u ∈ t2.kids, u ∈ s.row.L i) ↔ supports s.row (i+1) t
    rw [ih]
    constructor
    · rintro ⟨⟨F,d,h⟩,eq,m⟩
      let G := Function.update F i t2.kids
      have prev : ∀ j < i, G j=F j := fun j hj => Function.update_of_ne hj.ne ..
      have top : G i=t2.kids := Function.update_self ..
      refine ⟨G,?_,?_⟩
      · intro j hj u hu
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|rfl
        · exact d j h u (prev j h ▸ hu)
        exact m u (top ▸ hu)
      have hroot : Tree.node t2.root t2.kids = t2 := by cases t2; rfl
      rw [load,eq,top,load_eq (r := s.row) (s := s.row) rfl (fun _ _ => rfl) prev,h]
      exact Prod.ext rfl hroot
    rintro ⟨F,d,rfl⟩
    exact ⟨⟨F,fun _ j => d _ (by omega),rfl⟩,rfl,d i (by omega)⟩

theorem read_pack (n) (a : Code M K n) : (read n a).pack n=a := by
  have ag (r t : Book M K) (j : ℕ)
      (m : r.m=t.m) (h : ∀ i < j, r.g i=t.g i ∧ r.L i=t.L i) : r.pack j=t.pack j := by
    induction j with
    | zero => exact m
    | succ j ih =>
      rw [pack,pack,ih (fun _ i => h _ (by omega)),(h j (by omega)).1,(h j (by omega)).2]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [read,pack]
    have e : ((read n a.1).put n a.2.1 a.2.2).pack n = (read n a.1).pack n :=
      ag _ _ _ rfl (fun i h => ⟨Function.update_of_ne h.ne ..,Function.update_of_ne h.ne ..⟩)
    rw [e,ih]
    exact Prod.ext rfl (Prod.ext (Function.update_self ..) (Function.update_self ..))

theorem read_spec (n) (a : Code M K n) (t : Req M n) :
    a ∈ (layer M K n).read t ↔ supports (read n a).row n t := by
  rw [← pack_spec,read_pack]

end Book

theorem from_color {w c : Sizes} (h : ∀ i < n, w i ≤ K ∧ c i ≤ K) (a : C M w c n) :
    ∃ z : Code M K n, (Book.read n z).row = row w c n a := by
  induction n with
  | zero =>
    refine ⟨a.data,?_⟩
    have e : (fun i => Lang (M := M) (K := K) (n := i) ∅) =
        (fun i => (∅ : Set (Br M i))) := by
      funext i
      ext t
      exact ⟨fun ⟨_,d,_⟩ => False.elim (Finset.notMem_empty _ d),fun h => False.elim h⟩

    exact congrArg (fun f => Row.mk a.data (fun _ => 0) f) e
  | succ n ih =>
    have prev : ∀ i < n, w i ≤ K ∧ c i ≤ K := fun _ p => h _ (by omega)
    obtain ⟨v,eq⟩ := ih prev (trim a)
    obtain ⟨p,g⟩ := Device.represent (M := M) K w c n prev (h n (by omega)).1 a.data.2
    let j : Fin (K+1) := ⟨a.tag.2.val,lt_of_lt_of_le a.tag.2.isLt
      (Nat.succ_le_succ (h n (by omega)).2)⟩
    refine ⟨(v,j,p),?_⟩
    change ((Book.read n v).put n j p).row = _
    rw [Book.put_row,row]
    rw [eq,show Lang p = _ from g]

end Recognizer
end Cyclic
end Covering
