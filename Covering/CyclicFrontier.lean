module

public import Covering.CyclicEffectStep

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

abbrev layer (M : Type) [Fintype M] [DecidableEq M] (K n : ℕ) := Device.levels M K n

def single (K : ℕ) (x : M) : Symbol 0 K (layer M K 0) :=
  (({x} : Finset M),Fin.elim0,x,{x})

def initial (K : ℕ) (x : M) : Effects (Symbol 0 K (layer M K 0)) :=
  (single K x,
   (Finset.univ.filter fun p : M × M => x=p.1*p.2).image (fun p =>
     (single K p.1,single K p.2)),
   (Finset.univ.filter fun p : M × M × M => x=p.1*p.2.1*p.2.2).image
     (fun p => (single K p.1,single K p.2.1,single K p.2.2)),{single K x})

omit [Monoid M] in
theorem single_eq (x : M) : seen 0 K (layer M K 0) x = single K x := by
  refine Prod.ext rfl ?_
  apply Prod.ext
  · funext i
    exact Fin.elim0 i
  refine Prod.ext rfl ?_
  ext i
  classical
  unfold seen single
  exact ⟨fun h => Finset.mem_singleton.mpr (Finset.mem_filter.mp h).2,
    fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_singleton.mp h⟩⟩

theorem init_ok (x : M) : (request M K 0).Accurate (seen 0 K (layer M K 0)) x (initial K x) := by
  refine ⟨(single_eq x).symm,?_,?_,?_⟩
  · intro a b
    simp only [initial,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u,v⟩,m,rfl,rfl⟩
      exact ⟨u,v,m,single_eq _,single_eq _⟩
    rintro ⟨u,v,m,rfl,rfl⟩
    exact ⟨(u,v),m,(single_eq _).symm,(single_eq _).symm⟩
  · intro a b c
    simp only [initial,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨u,v,w⟩,m,rfl,rfl,rfl⟩
      exact ⟨u,v,w,⟨u*v,m,rfl⟩,single_eq _,single_eq _,single_eq _⟩
    rintro ⟨u,v,w,⟨z,m,d⟩,rfl,rfl,rfl⟩
    change z = @HMul.hMul M M M inferInstance u v at d
    subst z
    exact ⟨(u,v,w),m,(single_eq _).symm,(single_eq _).symm,(single_eq _).symm⟩
  intro a
  rw [show (initial K x).2.2.2 = {single K x} from rfl,Finset.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨x,⟨rfl,trivial⟩,single_eq _⟩
  rintro ⟨u,⟨h,_⟩,rfl⟩
  change (u : M) = x at h
  subst x
  exact single_eq _

def treesOf (K : ℕ) (s : Finset (Effects (Symbol n K D))) :=
  Kind.run s (atTop n K D) (push n K D) (emptyKids n K D)

variable (M) (K)
def frontier : (n : ℕ) → Finset (Effects (Symbol n K (layer M K n)))
  | 0 => Finset.univ.image (initial K)
  | n+1 => rise (layer M K n) K (treesOf (layer M K n) K (frontier n))

def branches (n : ℕ) := treesOf (layer M K n) K (frontier M K n)

theorem frontier_exact (n) :
    (request M K n).Exact (seen n K (layer M K n)) (frontier M K n) := by
  induction n with
  | zero =>
    rw [frontier]
    constructor
    · intro a ha
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨x,trivial,init_ok _⟩
    intro x _
    exact ⟨_,Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,init_ok _⟩
  | succ n ih =>
    rw [frontier]
    exact rise_exact _ (Kind.tree_exact ih (fold_spec _ _ _))

theorem branches_exact (n) :
    (request M K n).trees.Exact (viewed n K (layer M K n)) (branches M K n) :=
  Kind.tree_exact (frontier_exact M K n) (fold_spec _ _ _)

end Recognizer
end Cyclic
end Covering
