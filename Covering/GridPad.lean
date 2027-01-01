module

public import Covering.GridLine

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Free.Alt Classes Representatives

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (w c : Sizes)

def pad (r : Req M 2) : (l : ℕ) → Req M (2+l)
  | 0 => r
  | l+1 => linked (c (2+l)) (pad r l) []

def strip : (l : ℕ) → Req M (2+l) → Req M 2
  | 0, r => r
  | l+1, r => strip l r.2.root

theorem pad_serves (x : Word A) (a : Col (sorts M w c 2)) (r : Req M 2)
    (h : serves w c 2 a r) (l j) :
    serves w c (2+l) (extend I b 2 w c x a l j) (pad c r l) := by
  induction l generalizing j with
  | zero => exact h
  | succ l ih =>
    erw [serves]
    exact ⟨rfl,ih (j+1),fun _ ht => (List.not_mem_nil ht).elim⟩

theorem strip_support (x : Word A) (l j) (r : Req M (2+l))
    (h : supported I b w c (2+l) j x r) :
    supported I b w c 2 (j+l) x (strip l r) := by
  induction l generalizing j with
  | zero => exact h
  | succ l ih =>
    obtain ⟨a,k,g⟩ := h
    have p := (eval I b w c (2+l) (j+1)).project_step _ (all_laws b j)
      a.tag.1 a.tag.2 x a.data.1 a.data.2 k
    erw [serves] at g
    rw [show j+(l+1)=j+1+l by omega]
    exact ih (j+1) _ ⟨_,p.1,g.2.1⟩

omit [Monoid M] [Finite M] in
theorem strip_moved (J : Req M 2 → Req M 2 → Prop) (r : Req M 2) (l) (s : Req M (2+l))
    (h : moved 2 J l s (pad c r l)) : J (strip l s) r := by
  induction l with
  | zero => exact h
  | succ l ih => exact ih _ h.1

omit [Monoid M] [Finite M] in
theorem pad_moved (J : Req M 2 → Req M 2 → Prop) (r s : Req M 2)
    (h : J s r) (l) : moved 2 J l (pad c s l) (pad c r l) := by
  induction l with
  | zero => exact h
  | succ l ih => exact ⟨ih,.nil⟩

noncomputable def oldInput (f : ℕ → Word A) (m : ℕ) : Req M 2 :=
  (c 1,line (series I f) 0 (m+1))

noncomputable def middleInput (f : ℕ → Word A) : Tree (Req M 0) :=
  .node (I.μ (f 0)) []

noncomputable def newInput (f : ℕ → Word A) (m : ℕ) : Req M 2 :=
  linked (c 1) (c 0,middleInput I f) [line (series I f) 0 (m+1)]

theorem old_serves (f : ℕ → Word A) (m j) (ok : sufficient M w c (2+j))
    (wide : m+1 ≤ w 1) (cmp : ∀ i < m+1, (positive b A j).compare.rel (f i) (f (i+1))) :
    serves w c (2+j) (oldRow I b 0 j w c (f 0) (gradeZero I w c (f 0)))
      (pad c (oldInput I c f m) j) := by
  apply pad_serves
  rw [serves]
  refine ⟨rfl,bare_serves I w c (f 0),?_⟩
  intro t ht
  change t ∈ [line (series I f) 1 m] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact line_fits I b w c j (fun i hi => ok i (by omega)) f 1 m wide
    (fun i hi => cmp i (by omega)) (cmp 0 (by omega))

theorem middle_serves (f : ℕ → Word A) (j) (one : w 0=1) :
    branch I b w c 0 (j+1) (f 0) (middleInput I f) := by
  rw [branch_classes I b w c 0 (j+1) (by intro i h; omega)]
  let z := point (positive b A (j+1)) (f 0)
  exact ⟨.node z [],by simp [vertices_node,one],by rw [Frame.above]; exact ⟨_,le_rfl,rfl,by simp⟩,
    .hit ⟨f 0,rfl,⟨(),I.μ (f 0)⟩,(start_graph I _ _).mpr rfl,rfl⟩ (by simp)⟩

theorem new_serves (f : ℕ → Word A) (m j) (ok : sufficient M w c (2+j))
    (wide : m+2 ≤ w 1) (cmp : ∀ i < m+1, (positive b A j).compare.rel (f i) (f (i+1))) :
    supported I b w c (2+j) 0 (f 0) (pad c (newInput I c f m) j) := by
  let p := f 0
  let a : Col (sorts M w c 1) := ⟨((),Fin.last _),(I.μ p,piAt I b w c 0 (j+1) p)⟩
  have ta : (eval I b w c 1 (j+1)).holds p a :=
    all_attachments I b w c 0 (j+1) p ⟨(),I.μ p⟩ ((start_graph I _ _).mpr rfl)
      (Fin.last _) (ok _ (by omega))
  refine ⟨oldRow I b 0 j w c p a,old_true I b 0 j w c ok p a ta,?_⟩
  apply pad_serves
  rw [serves]
  refine ⟨rfl,?_,?_⟩
  · erw [serves]
    exact ⟨rfl,rfl,fun _ h => (List.not_mem_nil h).elim⟩
  intro t ht
  change t ∈ [line (series I f) 0 (m+1)] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact line_fits I b w c j (fun i hi => ok i (by omega)) f 0 (m+1) wide
    (by simpa using cmp) ((positive b A j).compare.refl _)

end Grid
end Covering
