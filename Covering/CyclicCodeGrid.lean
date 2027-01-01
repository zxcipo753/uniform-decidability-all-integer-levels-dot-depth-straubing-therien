module

public import Covering.CyclicDevice

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

open Codes
namespace Device

variable {X : Type} (D : Device X) (K : ℕ)
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {w c : Sizes} {n : ℕ}

def models (D : Device (Req M n)) (w c : Sizes) :=
  ∀ a : Cyclic.C M w c n, ∃ i : D.B, ∀ x, i ∈ D.read x ↔ serves w c n a x

omit [DecidableEq M] in
theorem encode_language (D : Device (Req M n)) (m : models D w c)
    (sz : w n ≤ K) (E : Grid.D (sorts M w c n) (w n)) :
    ∃ s : Finset (D.Pos K), D.language K s = lang w c n E := by
  classical
  choose f hf using m
  let g (s : Set (Cyclic.C M w c n)) := (Set.toFinite s).toFinset.image f
  have e : (fun a s => ∃ b ∈ g s, b ∈ D.read a) = choiceAt (serves w c n) := by
    funext a s
    simp [g,choiceAt,hf]
  have fin : E.val.Finite := (finite_trees _).subset fun _ h => (E.property.1 _ h).1
  let code (t : ↥E.val) : D.Pos K := ⟨Codes.liftTree g t.val,(tree_mem _ _).mpr
    (by rw [Codes.tree_size]; exact ((E.property.1 _ t.property).1.trans sz))⟩
  let : Finite ↥E.val := fin.to_subtype
  refine ⟨(finite_range code).toFinset,?_⟩
  ext t
  have each (u : ↥E.val) : code u ∈ (D.machine K).start D.read t ↔
      Weak (choiceAt (serves w c n)) t u.val := by
    rw [machine,template_start]
    change Weak _ _ (Codes.liftTree g _) ↔ _
    rw [weak_map,e]
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨u,rfl⟩ := (finite_range code).mem_toFinset.mp hp
    exact ⟨_,u.property,(each u).mp h⟩
  rintro ⟨u,hu,h⟩
  exact ⟨_,(finite_range code).mem_toFinset.mpr ⟨⟨u,hu⟩,rfl⟩,(each ⟨u,hu⟩).mpr h⟩

theorem models_all (w c : Sizes) (n : ℕ) (sizes : ∀ j < n, w j ≤ K ∧ c j ≤ K) :
    models (levels M K n) w c := by
  induction n with
  | zero =>
    intro a
    refine ⟨a.data,?_⟩
    intro x
    change (a.data : M) ∈ ({x} : Finset M) ↔ a.data=x
    exact Finset.mem_singleton
  | succ n ih =>
    have m := ih (fun j hj => sizes j (by omega))
    intro a
    obtain ⟨i,e⟩ := m (trim a)
    obtain ⟨s,hs⟩ := encode_language K _ m (sizes n (by omega)).1 a.data.2
    let j : Fin (K+1) := ⟨a.tag.2.val,lt_of_lt_of_le a.tag.2.isLt
      (Nat.succ_le_succ (sizes n (by omega)).2)⟩
    let b : Entry K (levels M K n) := (i,j,s)
    refine ⟨b,?_⟩
    intro x
    change b ∈ (ascend K (levels M K n)).read x ↔ _
    rw [read_step,serves]
    let x2 : Br M n := x.2
    change (i ∈ (levels M K n).read x2.root ∧ j.val=x.1 ∧ ∀ t ∈ x2.kids,
        t ∈ (levels M K n).language K s) ↔
      ↑a.tag.2 = x.1 ∧ serves w c n (trim a) x2.root ∧ ∀ t ∈ x2.kids, allowed (serves w c n) a.data.2 t
    rw [e,hs]
    exact ⟨fun ⟨u,g,h⟩ => ⟨g,u,h⟩,fun ⟨g,u,h⟩ => ⟨u,g,h⟩⟩

theorem represent (w c : Sizes) (n : ℕ) (sizes : ∀ j < n, w j ≤ K ∧ c j ≤ K)
    (bound : w n ≤ K) (E : Grid.D (sorts M w c n) (w n)) :
    ∃ p : Finset ((levels M K n).Pos K), (levels M K n).language K p = lang w c n E :=
  encode_language K _ (models_all K w c n sizes) bound E

end Device
end Recognizer
end Cyclic
end Covering
