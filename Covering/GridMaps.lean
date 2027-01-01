module

public import Covering.GridMonoid

@[expose] public section
open Set
namespace Covering
namespace Grid
open Presentation Scene

/-- A small grade vector embeds into the large grid. Values on a
retained slice form a Galois insertion in the reverse direction. -/
structure Link (S T : Sorts) where
  grade : S.V → T.V
  inj : Function.Injective grade
  project : T.B →* S.B
  up : S.B → T.B
  adj : ∀ a b, up a ≤ b ↔ a ≤ project b
  inv : ∀ a, project (up a)=a

variable {S T : Sorts} {K L : ℕ}
namespace Link

variable (f : Link S T)

theorem mono : Monotone f.project :=
  fun _ _ h => (f.adj _ _).mp (((f.adj _ _).mpr le_rfl).trans h)

theorem up_mono : Monotone f.up :=
  fun _ _ h => (f.adj _ _).mpr (by rw [f.inv]; exact h)

def liftCol (a : Col S) : Col T := ⟨f.grade a.tag,f.up a.data⟩

theorem lift_le (a b : Col S) : f.liftCol a ≤ f.liftCol b ↔ a ≤ b := by
  change (f.grade a.tag=f.grade b.tag ∧ f.up a.data ≤ f.up b.data) ↔ _
  rw [f.inj.eq_iff,f.adj,f.inv]
  rfl

def pull (P : Scene T) : Scene S where
  X := P.X
  F := ⟨P.F.rel,P.F.refl,P.F.trans,fun x a => P.F.allows x (f.liftCol a)⟩
  start := P.start
  lower := fun h k => P.lower h ((f.lift_le _ _).mpr k)

def liftT := Codes.liftTree (Set.image f.liftCol)

theorem lift_size (t) : vertices (f.liftT t)=vertices t := Codes.tree_size _ _

theorem lift_marks (t) : everywhere Set.Nonempty (f.liftT t) ↔ everywhere Set.Nonempty t := by
  apply Tree.pieces_induction (P := fun u => everywhere Set.Nonempty (f.liftT u) ↔
    everywhere Set.Nonempty u) t
  intro a l _ ih
  unfold liftT at *
  simp only [Codes.liftTree,everywhere_node,image_nonempty,List.forall_mem_map]
  exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun h => ih i h

theorem lift_weak (t) :
    Weak (fun a b => f.liftCol '' a = b) t (f.liftT t) ∧
    Weak (fun b a => f.liftCol '' a = b) (f.liftT t) t := by
  apply Tree.pieces_induction (P := fun u =>
    Weak (fun a b => f.liftCol '' a = b) u (f.liftT u) ∧
    Weak (fun b a => f.liftCol '' a = b) (f.liftT u) u) t
  intro a l _ ih
  unfold liftT at *
  rw [Codes.liftTree]
  constructor
  · exact .hit rfl fun u hu => .skip (List.mem_map.mpr ⟨u,hu,rfl⟩) (ih u hu).1
  refine .hit rfl ?_
  intro u hu
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
  exact .skip hz (ih z hz).2

theorem lift_reflect {t u} (w : Weak Presentation.weight (f.liftT t) (f.liftT u)) :
    Weak Presentation.weight t u := by
  let r (a : Set (Col S)) (b : Set (Col T)) := Presentation.weight (f.liftCol '' a) b
  have k := Weak.compose (p := r) (s := Presentation.weight)
    (fun {a b c} m h => by rw [← m] at h; exact h) (f.lift_weak t).1 w
  refine Weak.compose (p := Presentation.weight) (r := r) ?_ k (f.lift_weak u).2
  rintro a c b h rfl i hi
  obtain ⟨_,⟨j,hj,rfl⟩,e⟩ := h _ ⟨i,hi,rfl⟩
  exact ⟨j,hj,(f.lift_le _ _).mp e⟩

theorem pull_test (P : Scene T) (t) (x : P.X) :
    (f.pull P).marks.above x t ↔ P.marks.above x (f.liftT t) := by
  revert x
  apply Tree.pieces_induction (P := fun u => ∀ x : P.X,
    (f.pull P).marks.above x u ↔ P.marks.above x (f.liftT u)) t
  intro a l _ ih x
  unfold liftT at *
  erw [Codes.liftTree,Frame.above,Frame.above]
  simp only [marks,pull,image_nonempty,forall_mem_image,List.forall_mem_map]
  exact exists_congr fun y => and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun hi => ih i hi y

def small (K : ℕ) (E : D T L) := (f.pull (trees E)).read K

variable (kl : K ≤ L)
include kl in
theorem read_small (P : Scene T) (t : Test S) :
    t ∈ ((f.pull P).read K).val ↔ vertices t ≤ K ∧ f.liftT t ∈ (P.read L).val := by
  constructor
  · rintro ⟨sz,x,hx,h⟩
    exact ⟨sz,by rw [f.lift_size]; exact sz.trans kl,x,hx,(f.pull_test P t x).mp h⟩
  rintro ⟨sz,_,x,hx,h⟩
  exact ⟨sz,x,hx,(f.pull_test P t x).mpr h⟩

include kl in
theorem small_iff (E : D T L) (t : Test S) :
    t ∈ (f.small K E).val ↔ vertices t ≤ K ∧ f.liftT t ∈ E.val := by
  unfold small
  rw [f.read_small kl,represent]

include kl in
theorem restrict_scene (P : Scene T) :
    f.small K (P.read L) = (f.pull P).read K := by
  apply Subtype.ext
  ext t
  rw [f.small_iff kl,f.read_small kl]

theorem wt_trans {a b c : Set (Col T)} (h : Presentation.weight a b)
    (k : Presentation.weight b c) : Presentation.weight a c := by
  intro i hi
  obtain ⟨j,hj,e⟩ := h _ hi
  obtain ⟨p,hp,d⟩ := k _ hj
  exact ⟨p,hp,e.trans d⟩

def large (L : ℕ) (E : D S K) : D T L := by
  refine ⟨{t | vertices t ≤ L ∧ everywhere Set.Nonempty t ∧
    ∃ u ∈ E.val, Weak Presentation.weight t (f.liftT u)},?_,?_⟩
  · exact fun _ k => ⟨k.1,k.2.1⟩
  rintro t ⟨_,_,u,hu,w⟩ v sz ne m
  exact ⟨sz,ne,u,hu,Weak.compose (r := Presentation.weight) (s := Presentation.weight)
    wt_trans m w⟩

include kl in
theorem lift_mem (E : D S K) {t} (h : t ∈ E.val) : f.liftT t ∈ (f.large L E).val := by
  obtain ⟨sz,ne⟩ := E.property.1 _ h
  exact ⟨by rw [f.lift_size]; exact sz.trans kl,(f.lift_marks t).mpr ne,t,h,
    Weak.refl (fun _ i hi => ⟨i,hi,le_rfl⟩) _⟩

include kl in
theorem adjD (E : D S K) (F : D T L) : f.large L E ≤ F ↔ E ≤ f.small K F := by
  constructor
  · intro h t ht
    exact (f.small_iff kl F t).mpr ⟨(E.property.1 t ht).1,h (f.lift_mem kl E ht)⟩
  rintro h t ⟨sz,ne,u,hu,w⟩
  exact F.property.2 _ ((f.small_iff kl F u).mp (h hu)).2 _ sz ne w

include kl in
theorem invD (E : D S K) : f.small K (f.large L E)=E := by
  refine le_antisymm ?_ ((f.adjD kl E _).mp le_rfl)
  intro t h
  obtain ⟨sz,_,ne,u,hu,w⟩ := (f.small_iff kl _ t).mp h
  exact E.property.2 _ hu _ sz ((f.lift_marks t).mp ne) (f.lift_reflect w)

theorem pull_pair (P Q : Scene T) (K) :
    (f.pull (P.pair Q)).read K = ((f.pull P).pair (f.pull Q)).read K := by
  apply le_antisymm
  · refine sim _ _ K (fun x => (x.1,x.2)) (fun _ h => h) (fun h => h) ?_
    rintro x a ⟨b,c,hb,hc,k⟩
    refine ⟨f.project b,f.project c,P.lower hb ⟨rfl,(f.adj _ _).mpr le_rfl⟩,
      Q.lower hc ⟨rfl,(f.adj _ _).mpr le_rfl⟩,?_⟩
    rw [← map_mul]
    exact (f.adj _ _).mp k
  refine sim _ _ K (fun x => (x.1,x.2)) (fun _ h => h) (fun h => h) ?_
  rintro x a ⟨b,c,hb,hc,k⟩
  refine ⟨f.up b,f.up c,hb,hc,(f.adj _ _).mpr ?_⟩
  rw [map_mul,f.inv,f.inv]
  exact k

def homD (h : K ≤ L) : D T L →* D S K where
  toFun := f.small K
  map_one' := by
    change f.small K ((units T).read L) = (units S).read K
    rw [f.restrict_scene h]
    apply le_antisymm
    · exact sim _ _ _ (fun _ => ()) (fun _ _ => mem_univ _) (fun _ => rfl)
        (fun {x a} m => ((f.adj a.data 1).mp m).trans_eq (map_one f.project))
    exact sim _ _ _ (fun _ => ()) (fun _ _ => mem_univ _) (fun _ => rfl)
      (fun {x a} m => (f.adj a.data 1).mpr (by rw [map_one]; exact m))
  map_mul' := by
    intro a b
    rw [← represent a,← represent b,read_product,f.restrict_scene h,f.restrict_scene h,f.restrict_scene h,read_product,f.pull_pair]

def extend {g h : ℕ} (kl : K ≤ L) (gh : g ≤ h) :
    Link (next S K g) (next T L h) where
  grade a := (f.grade a.1,Fin.castLE (Nat.succ_le_succ gh) a.2)
  inj := by
    rintro ⟨a,i⟩ ⟨b,j⟩ e
    exact Prod.ext (f.inj (congrArg Prod.fst e)) (Fin.ext (congrArg (fun p => p.2.val) e))
  project := f.project.prodMap (f.homD kl)
  up a := (f.up a.1,f.large L a.2)
  adj _ _ := and_congr (f.adj _ _) (f.adjD kl _ _)
  inv _ := Prod.ext (f.inv _) (f.invD kl _)

end Link
end Grid
end Covering
