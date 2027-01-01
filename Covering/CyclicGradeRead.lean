module

public import Covering.CyclicSummary

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
  (D : Device (Req M n))
set_option synthInstance.maxSize 8192

def less (v w : Vector n K) := ∃ i, (∀ j < i, v j=w j) ∧ v i < w i

instance (v w : Vector n K) : Decidable (less v w) := by unfold less; infer_instance

omit [DecidableEq M] [Monoid M] [Fintype M] in
theorem high_ok (x : Req M n) (h : within (cap K) n x) (i : ℕ) : high i n x ≤ K := by
  apply (high_bound _ _ _ _).mpr
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [within] at h
    rw [atMost]
    exact ⟨fun _ => h.1,all_mono ih h.2⟩

omit [DecidableEq M] [Monoid M] in
theorem compare_ok (x y : Br M n) (p : everywhere (within (cap K) n) x)
    (q : everywhere (within (cap K) n) y) :
    less (maximum n K D (viewed n K D x)) (maximum n K D (viewed n K D y)) ↔
      toLex (fun i : Fin n => largest (high i.val n) x) <
      toLex (fun i : Fin n => largest (high i.val n) y) := by
  have bound (z : Br M n) (h : everywhere (within (cap K) n) z) (i : Fin n) :
      (maximum n K D (viewed n K D z) i).val = largest (high i.val n) z := by
    rw [max_eq]
    exact Nat.min_eq_left ((large_le K z (high_bound i.val K n)).mpr
      (all_mono (fun x g => (high_bound _ _ _ _).mp (high_ok x g _)) h))
  constructor
  · rintro ⟨i,e,l⟩
    refine ⟨i,fun j hj => ?_,?_⟩
    · exact (bound _ p _).symm.trans ((congrArg Fin.val (e j hj)).trans (bound _ q _))
    exact (bound _ p _).symm.trans_lt (lt_of_lt_of_eq l (bound _ q _))
  rintro ⟨i,e,l⟩
  exact ⟨i,fun j hj => Fin.ext ((bound _ p _).trans ((e j hj).trans (bound _ q _).symm)),
    Fin.lt_def.mpr ((bound _ p _).trans_lt (lt_of_lt_of_eq l (bound _ q _).symm))⟩

def alterations (K : ℕ) (v : Effects (Branch n K D)) (j : Fin (K+1)) :=
  ((Finset.univ.filter fun i => i ≤ j).image fun i => carry n K D v.1 i) ∪
    ((v.2.2.2.filter fun b => less (maximum n K D b) (maximum n K D v.1)).biUnion fun b =>
      Finset.univ.image fun i => carry n K D b i)

theorem changes (x : Br M n) (p : everywhere (within (cap K) n) x) (j : Fin (K+1))
    {v} (e : (request M K n).trees.Accurate (viewed n K D) x v)
    (a : Symbol (n+1) K (Device.ascend K D)) :
    a ∈ alterations D K v j ↔ ∃ u, (request M K (n+1)).alters (j.val,x) u ∧
        seen (n+1) K (Device.ascend K D) u = a := by
  simp only [alterations,Finset.mem_union,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,e.1,e.2.2.2,altered]
  constructor
  · rintro (⟨i,l,rfl⟩|⟨_,⟨⟨y,⟨m,k⟩,rfl⟩,lt⟩,i,rfl⟩)
    · refine ⟨(i.val,x),?_,carry_eq _ _ _ _ _⟩
      exact ⟨⟨sync_refl change_id _,.inl ⟨rfl,l⟩⟩,Nat.le_of_lt_succ i.isLt,p⟩
    exact ⟨(i.val,y),⟨⟨m,.inr ((compare_ok D y x k p).mp lt)⟩,Nat.le_of_lt_succ i.isLt,k⟩,
      carry_eq _ _ _ _ _⟩
  rintro ⟨u,h,rfl⟩
  obtain ⟨m,k⟩ := h
  change Cyclic.change (n+1) u (j.val,x) at m
  change within (cap K) (n+1) u at k
  let i : Fin (K+1) := ⟨u.1,Nat.lt_succ_of_le k.1⟩
  have eq : carry n K D (viewed n K D u.2) i =
      seen (n+1) K (Device.ascend K D) u := (carry_eq n K D u.2 i).symm
  rcases m.2 with ⟨z,l⟩|lt
  · exact .inl ⟨i,l,by rw [← show u.2=x from z]; exact eq⟩
  exact .inr ⟨_,⟨⟨u.2,⟨m.1,k.2⟩,rfl⟩,(compare_ok D _ _ k.2 p).mpr lt⟩,i,eq⟩

end Recognizer
end Cyclic
end Covering
