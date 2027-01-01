module

public import Covering.CyclicEffectReach

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

namespace Kind
variable {X A B C : Type} {D : Kind X}
  [DecidableEq B] [DecidableEq C] [Fintype C]
  {s : Finset (Effects A)} {top : A → C → B} {push : B → C → C} {base : C}
  {f : X → A} {g : Tree X → B} {z : List (Tree X) → C}

set_option synthInstance.maxSize 4096
def run (s : Finset (Effects A)) (top : A → C → B) (push : B → C → C) (base : C) :=
  (s ×ˢ collect s top push base).image fun t => pairEffects top t.1 t.2

theorem tree_exact (e : D.Exact f s) (h : Fold f g z top push base) :
    D.trees.Exact g (run s top push base) := by
  have k := forest_exact e h
  constructor
  · intro i hi
    obtain ⟨⟨p,q⟩,hp,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨m,y⟩ := Finset.mem_product.mp hp
    obtain ⟨x,hx,ex⟩ := e.sound p m
    obtain ⟨l,hl,el⟩ := k.sound q y
    exact ⟨.node x l,by change everywhere D.allowed _; rw [everywhere_node]; exact ⟨hx,hl⟩,
      D.split_node.accurate top h.node ex el⟩
  rintro ⟨x,l⟩ a
  change everywhere D.allowed (.node x l) at a
  rw [everywhere_node] at a
  obtain ⟨p,hp,ep⟩ := e.complete x a.1
  obtain ⟨q,hq,eq⟩ := k.complete l a.2
  exact ⟨_,Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,rfl⟩,
    D.split_node.accurate top h.node ep eq⟩

end Kind
variable {M : Type} [Monoid M] {K n : ℕ}

def request (M : Type) [Monoid M] (K n : ℕ) : Kind (Req M n) where
  allowed := within (cap K) n
  mul := mulR n
  alters x y := change n y x ∧ within (cap K) n y

omit [Monoid M] in
theorem change_id (x : Req M n) : change n x x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [change_succ]
    exact ⟨sync_refl ih _,.inl ⟨rfl,le_rfl⟩⟩

theorem altered (x y : Br M n) : (request M K n).trees.alters x y ↔
    Sync (change n) y x ∧ everywhere (within (cap K) n) y := by
  constructor
  · intro h
    refine ⟨sync_mono (fun _ _ m => m.1) h,?_⟩
    change Sync _ y x at h
    induction h with
    | node m l _ ih =>
      rw [everywhere_node]
      exact ⟨m.2,by simpa only [List.forall_mem_map]⟩
  rintro ⟨h,z⟩
  induction h with
  | node m l _ ih =>
    rw [everywhere_node,List.forall_mem_map] at z
    exact Sync.node ⟨m,z.1⟩ l fun t ht => ih t ht (z.2 t ht)

theorem raised_three (x y u v : Req M (n+1)) :
    (request M K (n+1)).three x y u v ↔
      x.1=y.1 ∧ x.1=u.1 ∧ x.1=v.1 ∧ (request M K n).trees.three x.2 y.2 u.2 v.2 := by
  constructor
  · rintro ⟨b,h,k⟩
    change mulR (n+1) x b v at h
    change mulR (n+1) b y u at k
    rw [mulR] at h k
    exact ⟨h.1.trans k.1,h.1.trans k.2.1,h.2.1,b.2,h.2.2,k.2.2⟩
  rintro ⟨a,b,c,t,d,e⟩
  exact ⟨(x.1,t),⟨rfl,c,d⟩,a,b,e⟩

end Recognizer
end Cyclic
end Covering
