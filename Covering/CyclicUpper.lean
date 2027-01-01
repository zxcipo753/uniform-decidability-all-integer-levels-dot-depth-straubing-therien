module

public import Covering.CyclicOld

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000


def existsD {X : Type} (l : List X) (p : X → Prop) (d : ∀ i, Decidable (p i)) :
    Decidable (∃ i ∈ l, p i) :=
  decidable_of_iff (l.any (fun i => @decide _ (d i)) = true) (by simp)

abbrev rows (T : List (Book M K)) := T.map Book.row

variable (T : List (Book M K)) (r s : Book M K) (k l : ℕ)

def answers := ∀ F, valid r.row F (k+2+l) → response r.row s.row k l F

instance answersD : Decidable (answers r s k l) := by
  letI : Decidable (∀ i < k+2+l, k+2 ≤ i → ∀ t ∈ r.row.L i, movedBranch s.row i t) :=
    boundD _ _ fun i => by
      letI : Decidable (∀ t ∈ r.row.L i, movedBranch s.row i t) := syncD (r.L i) (s.L i)
      infer_instance
  refine decidable_of_iff ((∃ p, s.offers (k+1) p ∧ r.fits (k+1) p) ∧
    ∀ i < k+2+l, k+2 ≤ i → ∀ t ∈ r.row.L i, movedBranch s.row i t) ?_
  rw [← Book.old_iff r s k l]
  constructor
  · rintro ⟨v,u⟩ F d
    exact ⟨v F d,fun i le lt t ht => u i lt le t (d i lt t ht)⟩
  intro h
  exact ⟨fun F d => (h F d).1,fun i lt le t ht =>
    (h _ (just_valid ht)).2 i le lt t (just_mem _ _)⟩

def highSide (p : Plan M K k) :=
  ∀ D ∈ Lang p, ∃ a ∈ T, acceptsChild a.row k D ∧ answers r a k l

instance highD (p : Plan M K k) : Decidable (highSide T r k l p) := by
  let test (v : Effects (View M K k)) := ∃ a ∈ T, a.takes k v.1 ∧ answers r a k l
  letI : DecidablePred test := fun v => existsD T _ (fun a => inferInstance)
  unfold highSide
  refine inspect p test _ ?_
  intro t v e
  unfold test
  rw [e.1]
  simp only [Book.takes_iff]

omit [Monoid M] in
theorem high_okay (p : Plan M K k) (h : highSide T r k l p) :
    upper (rows T) k l r.row (Lang p) := by
  rintro D hd _ ⟨F,d,rfl⟩
  obtain ⟨a,m,g,u⟩ := h D hd
  obtain ⟨b,j,y⟩ := (response_iff D).mpr ⟨g,u F d⟩
  exact ⟨b,j,a.row,List.mem_map_of_mem m,y⟩

theorem high_complete {w c : Sizes} (p : Plan M K k)
    (rep : ∀ s ∈ rows T, ∃ a : C M w c (k+2+l), s=row w c (k+2+l) a)
    (h : upper (rows T) k l r.row (Lang p)) : highSide T r k l p := by
  intro D hd
  obtain ⟨s,m,u⟩ := (uniform_response rep).mp h D hd
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  exact ⟨a,ha,u⟩

def mentioned (k) (v : View M K k) := ∃ a ∈ T, a.takes k v

instance (k) (v : View M K k) : Decidable (mentioned T k v) :=
  existsD T _ (fun _ => inferInstance)

omit [Monoid M] in
theorem mention_eq (t : Br M k) :
    mentioned T k (obs K t) ↔ ∃ g, listed (rows T) (k+1) (g,t) := by
  unfold mentioned
  simp only [Book.takes_iff]
  constructor
  · rintro ⟨s,h,g,e⟩
    exact ⟨g,s.row,List.mem_map_of_mem h,e⟩
  rintro ⟨g,_,m,h⟩
  obtain ⟨s,d,rfl⟩ := List.mem_map.mp m
  exact ⟨s,d,g,h⟩

end Recognizer
end Cyclic
end Covering
