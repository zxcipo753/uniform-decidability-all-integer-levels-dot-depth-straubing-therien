module

public import Covering.CyclicEffectTree

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer

variable {M : Type} [Fintype M] [DecidableEq M] (n K : ℕ) (D : Device (Req M n))
set_option synthInstance.maxSize 8192

abbrev Vector (n K : ℕ) := Fin n → Fin (K+1)
abbrev Symbol := Finset D.B × Vector n K × M × Finset M
abbrev Children := Finset (D.Mask K) × Vector n K × Finset M
abbrev Branch := Symbol n K D × Children n K D

def clip (K i : ℕ) : Fin (K+1) := ⟨min i K,by omega⟩

def maximum (b : Branch n K D) : Vector n K :=
  fun i => max (b.1.2.1 i) (b.2.2.1 i)

def emptyKids : Children n K D := (∅,fun _ => clip K 0,Finset.univ)

def atTop (a : Symbol n K D) (l : Children n K D) : Branch n K D := (a,l)

def push (a : Branch n K D) (l : Children n K D) : Children n K D :=
  (insert (D.runRoot K a.1.1 a.2.1) l.1,fun i => max (maximum n K D a i) (l.2.1 i),
    a.1.2.2.2 ∩ a.2.2.2 ∩ l.2.2)

noncomputable section

def seen (x : Req M n) : Symbol n K D := by
  classical
  exact (D.read x,fun i => clip K (high i.val n x),Cyclic.label n x,
    Finset.univ.filter fun m => uniform m n x)

def below (l : List (Br M n)) : Children n K D := by
  classical
  exact (D.children K l,fun i => clip K (peak (largest (high i.val n)) l),
    Finset.univ.filter fun m => ∀ t ∈ l, everywhere (uniform m n) t)

def viewed (t : Br M n) : Branch n K D := (seen n K D t.root,below n K D t.kids)

theorem clip_max (i j) : clip K (max i j) = max (clip K i) (clip K j) := by
  apply Fin.ext
  simp only [clip,Fin.val_max]
  omega

omit [DecidableEq M] in
theorem max_eq (t : Br M n) (i : Fin n) :
    maximum n K D (viewed n K D t) i = clip K (largest (high i.val n) t) := by
  rw [large_node,clip_max]
  rfl

theorem fold_spec :
    Kind.Fold (seen n K D) (viewed n K D) (below n K D)
      (atTop n K D) (push n K D) (emptyKids n K D) := by
  classical
  refine ⟨fun _ _ => rfl,?_,?_⟩
  · intro t l
    apply Prod.ext
    · obtain ⟨a,r⟩ := t
      change D.children K (.node a r::l) = insert (D.runRoot K (D.read a) (D.children K r)) _
      rw [← D.node]
      simp [Device.children,below]
    apply Prod.ext
    · funext i
      change clip K (peak (largest (high i.val n)) (t::l)) =
        max (maximum n K D (viewed n K D t) i) (clip K (peak (largest (high i.val n)) l))
      rw [max_eq,← clip_max]
      congr 1
      simp [peak]
    obtain ⟨a,r⟩ := t
    ext m
    change _ ↔ m ∈ ((seen n K D a).2.2.2 ∩ (below n K D r).2.2 ∩ (below n K D l).2.2)
    rw [Finset.mem_inter,Finset.mem_inter]
    simp [below,seen,everywhere_node,and_assoc]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    change clip K (peak _ []) = _
    simp [peak,emptyKids]
  ext m
  simp [emptyKids,below]

end

def carry (b : Branch n K D) (j : Fin (K+1)) : Symbol (n+1) K (Device.ascend K D) :=
  (Device.rootSet K D b.1.1 j.val b.2.1,
    fun i => if h : i.val < n then maximum n K D b ⟨i.val,h⟩ else j,
    b.1.2.2.1,b.1.2.2.2 ∩ b.2.2.2)

theorem carry_eq (t : Br M n) (j : Fin (K+1)) :
    seen (n+1) K (Device.ascend K D) (j.val,t) = carry n K D (viewed n K D t) j := by
  classical
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i
    change clip K (high i.val (n+1) (j.val,t)) =
      if h : i.val < n then maximum n K D (viewed n K D t) ⟨i.val,h⟩ else j
    have eq (y : Req M (n+1)) : high i.val (n+1) y =
        if i.val=n then y.1 else largest (high i.val n) y.2 := by rw [high_succ]
    erw [eq (j.val,t)]
    split_ifs with a b b
    · omega
    · exact Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ j.isLt))
    · exact (max_eq n K D t ⟨i.val,b⟩).symm
    omega
  apply Prod.ext
  · rfl
  obtain ⟨a,l⟩ := t
  ext m
  change _ ↔ m ∈ ((seen n K D a).2.2.2 ∩ (below n K D l).2.2)
  rw [Finset.mem_inter]
  simp [seen,below,uniform,everywhere_node]

end Recognizer
end Cyclic
end Covering
