module

public import Covering.GridSharp

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Free.Alt

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (w c : Sizes)

def single (m : M) : Scene (top M) where
  X := Unit
  F := ⟨Eq,fun _ => rfl,Eq.trans,fun _ a => a.data=m⟩
  start := univ
  lower := fun h k => (show _ = _ from k.2).trans h

theorem single_mul (m s : M) (k) :
    (single (m*s)).read k=(single m).read k*(single s).read k := by
  rw [read_product]
  apply le_antisymm
  · refine Scene.sim _ _ _ (fun _ => ((),())) (fun _ _ => ⟨trivial,trivial⟩)
      (fun _ => ⟨rfl,rfl⟩) ?_
    exact fun h => ⟨m,s,rfl,rfl,h⟩
  refine Scene.sim _ _ _ (fun _ => ()) (fun _ _ => trivial) (fun _ => rfl) ?_
  rintro x a ⟨p,q,h,g,l⟩
  change p=m at h
  change q=s at g
  subst p q
  exact l

def singleAt (k : ℕ) (m : M) : (top M).B × D (top M) k := (m,(single m).read k)

noncomputable def gradeZero (x : Word A) : Col (sorts M w c 1) :=
  ⟨((),0),singleAt (w 0) (I.μ x)⟩

theorem single_profile (x : Word A) (k n : ℕ) :
    (single (I.μ x)).read k ≤ (initial I).profile (positive b A n).compare k x := by
  refine Scene.sim _ _ _ (fun _ => x) (fun _ _ => rfl)
    (fun _ => (positive b A n).compare.refl _) ?_
  intro y a h
  exact ⟨x,(positive b A n).compare.same_refl _,(start_graph I x a.data).mpr (Eq.symm h)⟩

theorem grade_zero_true (x : Word A) (n : ℕ) :
    (eval I b w c 1 n).holds x (gradeZero I w c x) := by
  let f := singleAt (M := M) (w 0)
  intro T tab ht
  apply graph_hull (words A) I.μ I.mul (fun m => (I.fiber m).isClosed) x
    (fun y m => T y (f m)) ⟨fun m => tab.closed _,?_⟩
  · rintro y m ⟨k,e⟩
    subst m
    apply ht
    exact ⟨_,⟨⟨k,rfl⟩,single_profile I b y (w 0) n⟩,le_rfl⟩
  intro y z m s h g
  have mul : f (m*s)=f m*f s := Prod.ext rfl (single_mul m s _)
  rw [mul]
  exact tab.mul h g

omit [Finite A] in
theorem grade_zero_idem (x : Word A) (h : x*x=x) :
    (gradeZero I w c x).data * (gradeZero I w c x).data = (gradeZero I w c x).data := by
  have e : I.μ x*I.μ x=I.μ x := (I.mul x x).symm.trans (congrArg I.μ h)
  exact Prod.ext e ((single_mul _ _ _).symm.trans (congrArg (fun m => (single m).read (w 0)) e))

def bare (m : M) : Req M 1 := linked 0 m []

omit [Finite A] in
theorem bare_serves (x : Word A) : serves w c 1 (gradeZero I w c x) (bare (I.μ x)) := by
  rw [serves]
  exact ⟨rfl,rfl,fun _ h => nomatch h⟩

theorem bare_label (n : ℕ) (x : Word A) (m : M)
    (h : supported I b w c 1 n x (bare m)) : I.μ x=m := by
  obtain ⟨a,k,z⟩ := h
  rw [serves] at z
  exact (true_label I b w c 1 n x a k).trans z.2.1

end Grid
end Covering
