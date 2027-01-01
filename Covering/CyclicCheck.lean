module

public import Covering.CyclicAtomTest

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000

variable {A : Type} [Fintype A] [DecidableEq A] (I : Input A M) [∀ m a, Decidable (a ∈ I.alph m)] (b : Basis)
  (T : List (Book M K))
variable (p : List (Book M K)) (s : Book M K)


def weakenTest (n : ℕ) :=
  ∃ r ∈ p, s.row.m=r.row.m ∧ (agree r.row s.row n ∨ ∃ k < n, raiseAt r.row s.row k) ∧
    ∀ i < n, s.row.L i ⊆ r.row.L i

instance (n : ℕ) : Decidable (weakenTest p s n) := by
  unfold weakenTest
  refine existsD p _ fun r => ?_
  letI : Decidable (∃ k < n, raiseAt r.row s.row k) := someD n _ fun _ => inferInstance
  letI : Decidable (∀ i < n, s.row.L i ⊆ r.row.L i) :=
    boundD n _ fun i => subD (s.L i) (r.L i)
  infer_instance

def productTest (n : ℕ) :=
  ∃ r ∈ p, ∃ q ∈ p, agree r.row s.row n ∧ agree q.row s.row n ∧ factor n s.row r.row q.row

instance (n : ℕ) : Decidable (productTest p s n) := by
  unfold productTest
  exact existsD p _ fun _ => existsD p _ fun _ => inferInstance

def insertionTest (n : ℕ) :=
  ∃ r ∈ p, ∃ k < n, ∃ z : Plan M K k, Insertion n k r.row s.row (Lang z) ∧
    ((n=k+1 ∧ bottom I b (rows T) k r.row (Lang z)) ∨
      ∃ l < n, n=k+2+l ∧ highSide T r k l z)

instance (n : ℕ) : Decidable (insertionTest I b T p s n) := by
  unfold insertionTest
  refine existsD p _ fun r => someD n _ fun k => ?_
  letI : ∀ z : Plan M K k, Decidable (Insertion n k r.row s.row (Lang z)) :=
    Book.insertD s r n k
  letI : ∀ z : Plan M K k, Decidable (bottom I b (rows T) k r.row (Lang z)) := lowD I b T r k
  letI : ∀ z : Plan M K k, Decidable (∃ l < n, n=k+2+l ∧ highSide T r k l z) :=
    fun _ => someD n _ fun _ => inferInstance
  infer_instance

def checks (n : ℕ) :=
  atomTest I b (rows T) n s.row ∨ weakenTest p s n ∨ productTest p s n ∨
    insertionTest I b T p s n

instance (n : ℕ) : Decidable (checks I b T p s n) := by
  letI := atomD I b T s n
  unfold checks
  infer_instance

omit [Fintype A] [DecidableEq A] [∀ m a, Decidable (a ∈ I.alph m)]

theorem checks_sound (h : checks I b T p s n) :
    Rule I b (rows T) (rows p) n s.row := by
  rcases h with a|⟨r,m,e,g,d⟩|⟨r,m,q,u,g,j,d⟩|⟨r,m,k,_,z,i,g⟩
  · exact .atom a
  · exact .weaken (List.mem_map_of_mem m) e g d
  · exact .product (List.mem_map_of_mem m) (List.mem_map_of_mem u) g j d
  rcases g with ⟨rfl,h⟩|⟨l,_,rfl,h⟩
  · exact .low (List.mem_map_of_mem m) trivial i h
  exact .high (List.mem_map_of_mem m) trivial i (high_okay T r k l z h)

theorem checks_complete {w c : Sizes} (sizes : ∀ i < n, w i ≤ K ∧ c i ≤ K)
    (rep : ∀ y ∈ rows T, ∃ a : C M w c n, y=row w c n a)
    {y} (e : y=s.row) (h : Derives (fromGrid M w c) I b (rows T) (rows p) n y) :
    checks I b T p s n := by
  cases h with
  | atom a => exact .inl (e ▸ a)
  | weaken m a g d =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    subst_vars
    exact .inr (.inl ⟨r,hr,a,g,d⟩)
  | product m a g d f =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
    subst_vars
    exact .inr (.inr (.inl ⟨r,hr,q,hq,g,d,f⟩))
  | @low k _ _ _ m z i h =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    obtain ⟨E,rfl⟩ := z
    obtain ⟨u,e'⟩ := Device.represent (M := M) K w c k (fun _ p => sizes _ (by omega))
      (sizes k (by omega)).1 E
    rw [← e'] at i h
    subst_vars
    exact .inr (.inr (.inr ⟨r,hr,k,by omega,u,i,.inl ⟨rfl,h⟩⟩))
  | @high k l _ _ _ m z i h =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
    obtain ⟨E,rfl⟩ := z
    obtain ⟨u,e'⟩ := Device.represent (M := M) K w c k (fun _ p => sizes _ (by omega))
      (sizes k (by omega)).1 E
    rw [← e'] at i h
    subst_vars
    exact .inr (.inr (.inr ⟨r,hr,k,by omega,u,i,
      .inr ⟨l,by omega,rfl,high_complete T r k l u rep h⟩⟩))

end Recognizer
end Cyclic
end Covering
