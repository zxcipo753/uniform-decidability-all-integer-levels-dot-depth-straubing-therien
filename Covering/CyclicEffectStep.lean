module

public import Covering.CyclicGradeRead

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

def liftEffects (K) (j : Fin (K+1)) (v : Effects (Branch n K D)) :
    Effects (Symbol (n+1) K (Device.ascend K D)) :=
  let f := fun b => carry n K D b j
  (f v.1,v.2.1.image (fun z => (f z.1,f z.2)),
    v.2.2.1.image (fun z => (f z.1,f z.2.1,f z.2.2)),alterations D K v j)

theorem accurate_lift (x : Br M n) (p : everywhere (within (cap K) n) x) (j : Fin (K+1))
    {v} (e : (request M K n).trees.Accurate (viewed n K D) x v) :
    (request M K (n+1)).Accurate (seen (n+1) K (Device.ascend K D)) (j.val,x)
      (liftEffects D K j v) := by
  refine ⟨?_,?_,?_,changes D x p j e⟩
  · exact (congrArg (fun z => carry n K D z j) e.1).trans (carry_eq _ _ _ _ _).symm
  · intro a b
    simp only [liftEffects,Finset.mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_,_⟩,h,rfl,rfl⟩
      obtain ⟨u,w,m,rfl,rfl⟩ := (e.2.1 _ _).mp h
      exact ⟨(j.val,u),(j.val,w),⟨rfl,rfl,m⟩,carry_eq _ _ _ _ _,carry_eq _ _ _ _ _⟩
    rintro ⟨⟨i,u⟩,⟨l,w⟩,⟨a,b,m⟩,rfl,rfl⟩
    change j.val=i at a
    change j.val=l at b
    subst i l
    exact ⟨(_,_),(e.2.1 _ _).mpr ⟨u,w,m,rfl,rfl⟩,(carry_eq _ _ _ _ _).symm,(carry_eq _ _ _ _ _).symm⟩
  intro a b c
  simp only [liftEffects,Finset.mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨_,_,_⟩,h,rfl,rfl,rfl⟩
    obtain ⟨u,w,z,m,rfl,rfl,rfl⟩ := (e.2.2.1 _ _ _).mp h
    exact ⟨(j.val,u),(j.val,w),(j.val,z),(raised_three _ _ _ _).mpr ⟨rfl,rfl,rfl,m⟩,carry_eq _ _ _ _ _,
      carry_eq _ _ _ _ _,carry_eq _ _ _ _ _⟩
  rintro ⟨⟨i,u⟩,⟨l,w⟩,⟨s,z⟩,h,rfl,rfl,rfl⟩
  obtain ⟨a,b,c,m⟩ := (raised_three _ _ _ _).mp h
  change j.val=i at a
  change j.val=l at b
  change j.val=s at c
  subst i l s
  exact ⟨(_,_,_),(e.2.2.1 _ _ _).mpr ⟨u,w,z,m,rfl,rfl,rfl⟩,(carry_eq _ _ _ _ _).symm,(carry_eq _ _ _ _ _).symm,
    (carry_eq _ _ _ _ _).symm⟩

def rise (K) (s : Finset (Effects (Branch n K D))) :=
  (Finset.univ ×ˢ s).image fun p => liftEffects D K p.1 p.2

theorem rise_exact {s} (e : (request M K n).trees.Exact (viewed n K D) s) :
    (request M K (n+1)).Exact (seen (n+1) K (Device.ascend K D)) (rise D K s) := by
  constructor
  · intro a ha
    obtain ⟨⟨i,v⟩,m,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨x,p,h⟩ := e.sound v (Finset.mem_product.mp m).2
    exact ⟨(i.val,x),⟨Nat.le_of_lt_succ i.isLt,p⟩,accurate_lift D x p i h⟩
  rintro ⟨j,x⟩ ⟨b,p⟩
  let i : Fin (K+1) := ⟨j,Nat.lt_succ_of_le b⟩
  obtain ⟨v,m,h⟩ := e.complete x p
  exact ⟨_,Finset.mem_image.mpr ⟨(i,v),Finset.mem_product.mpr ⟨Finset.mem_univ _,m⟩,rfl⟩,
    accurate_lift D x p i h⟩

end Recognizer
end Cyclic
end Covering
