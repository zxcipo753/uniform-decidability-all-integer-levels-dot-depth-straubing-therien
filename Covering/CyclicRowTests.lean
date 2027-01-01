module

public import Covering.CyclicBook

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000


def boundD (n : ℕ) (p : ℕ → Prop) (d : ∀ i, Decidable (p i)) : Decidable (∀ i < n, p i) :=
  letI : DecidablePred p := d
  decidable_of_iff (∀ i : Fin n, p i.val)
    ⟨fun h i hi => h ⟨i,hi⟩,fun h i => h i i.isLt⟩

def someD (n : ℕ) (p : ℕ → Prop) (d : ∀ i, Decidable (p i)) : Decidable (∃ i < n, p i) :=
  letI : DecidablePred p := d
  decidable_of_iff (∃ i : Fin n, p i.val)
    ⟨fun ⟨i,h⟩ => ⟨i,i.isLt,h⟩,fun ⟨i,hi,h⟩ => ⟨⟨i,hi⟩,h⟩⟩

namespace Book
variable (s r q : Book M K)

instance agreeD (n : ℕ) : Decidable (agree r.row s.row n) :=
  boundD n _ fun _ => inferInstance

instance raiseD (k : ℕ) : Decidable (raiseAt r.row s.row k) := by
  unfold raiseAt
  infer_instance

instance factorD (n : ℕ) : Decidable (factor n s.row r.row q.row) := by
  unfold factor
  exact @instDecidableAnd _ _ inferInstance
    (boundD n _ fun i => mulD (s.L i) (r.L i) (q.L i))

def insertD (n k : ℕ) (p : Plan M K k) :
    Decidable (Insertion n k r.row s.row (Lang p)) := by
  letI : Decidable (∀ i < n, i ≠ k → s.row.L i ⊆ r.row.L i) :=
    boundD n _ fun i => by
      letI : Decidable (s.row.L i ⊆ r.row.L i) := subD (s.L i) (r.L i)
      infer_instance
  letI : Decidable (∀ t ∈ s.row.L k, ∃ D ∈ Lang p, sandwich r.row k D t) :=
    tripleD (s.L k) (r.L k) p
  exact decidable_of_iff (factor n r.row r.row r.row ∧ s.row.m=r.row.m ∧
    raiseAt r.row s.row k ∧ (∀ i < n, i ≠ k → s.row.L i ⊆ r.row.L i) ∧
    ∀ t ∈ s.row.L k, ∃ D ∈ Lang p, sandwich r.row k D t)
    ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩⟩

def takes (k) (v : View M K k) :=
  s.pack k ∈ v.1.1 ∧ ∀ u ∈ v.2.1, ∃ i ∈ s.L k, i ∈ u

instance (k) (v : View M K k) : Decidable (s.takes k v) := by unfold takes; infer_instance

omit [Monoid M] in
theorem takes_iff (k) (t : Br M k) :
    s.takes k (obs K t) ↔ acceptsChild s.row k t := by
  have e (j : ℕ) : supports s.row (k+1) (j,t) ↔ s.takes k (obs K t) ∧ (s.g k).val=j := by
    refine (s.pack_spec (k+1) (j,t)).symm.trans ?_
    refine (Device.read_step K (layer M K k) (s.pack (k+1)) (j,t)).trans ?_
    unfold takes obs viewed seen below
    simp only [Device.children,List.mem_toFinset,List.forall_mem_map]
    exact ⟨fun ⟨a,b,c⟩ => ⟨⟨a,c⟩,b⟩,fun ⟨⟨a,c⟩,b⟩ => ⟨a,b,c⟩⟩
  exact ⟨fun h => ⟨_,(e _).mpr ⟨h,rfl⟩⟩,fun ⟨j,h⟩ => ((e j).mp h).1⟩

end Book

end Recognizer
end Cyclic
end Covering
