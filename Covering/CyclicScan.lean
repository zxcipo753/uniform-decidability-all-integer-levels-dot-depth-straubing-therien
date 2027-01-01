module

public import Covering.CyclicCheck

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000

variable {A : Type} [Fintype A] (I : Input A M) [∀ m a, Decidable (a ∈ I.alph m)] (b : Basis)
  (T : List (Book M K))


def scan (n : ℕ) (p : List (Book M K)) : List (Book M K) → Bool
  | [] => true
  | s::q => decide (checks I b T p s n) && scan n (p++[s]) q

omit [Fintype A] [∀ m a, Decidable (a ∈ I.alph m)] [DecidableEq M] in
theorem all_rows {w c : Sizes} {L} (h : finiteList I b w c n L) :
    ∀ y ∈ L, ∃ a : C M w c n, y=row w c n a := by
  intro y hy
  obtain ⟨p,q,e⟩ := List.append_of_mem hy
  exact (h p y q e).1

theorem scan_sound (p q : List (Book M K)) (g : scan I b T n p q=true) :
    ∀ l y v, rows q=l++y::v → Rule I b (rows T) (rows p++l) n y := by
  induction q generalizing p with
  | nil =>
    intro l y v e
    simp [rows] at e
  | cons s q ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq] at g
    rintro (_|⟨a,l⟩) y v e
    · rw [List.append_nil]
      have k : s.row=y := (List.cons.inj e).1
      exact k ▸ checks_sound I b T p s g.1
    obtain ⟨rfl,h⟩ := List.cons.inj e
    have u := ih _ g.2 l y v h
    simpa only [rows,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append] using u

theorem scan_complete {w c : Sizes} (sizes : ∀ i < n, w i ≤ K ∧ c i ≤ K)
    (h : finiteList I b w c n (rows T)) (p q : List (Book M K)) (e : T=p++q) :
    scan I b T n p q=true := by
  induction q generalizing p with
  | nil => rfl
  | cons s q ih =>
    rw [scan,Bool.and_eq_true,decide_eq_true_eq]
    have g : rows T=rows p++s.row::rows q := by rw [e]; simp [rows]
    exact ⟨checks_complete I b T p s sizes (all_rows I b h) rfl (h _ _ _ g).2,
      ih _ (by simp [e])⟩

omit [Fintype A] [∀ m a, Decidable (a ∈ I.alph m)] in
theorem encode_rows {w c : Sizes} (sizes : ∀ i < n, w i ≤ K ∧ c i ≤ K)
    {L} (h : finiteList I b w c n L) :
    ∃ l : List (Code M K n), rows (l.map (Book.read n))=L := by
  have rep := all_rows I b h
  clear h
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons s q ih =>
    obtain ⟨a,rfl⟩ := rep _ List.mem_cons_self
    obtain ⟨v,m⟩ := from_color sizes a
    obtain ⟨l,e⟩ := ih (fun _ u => rep _ (List.mem_cons_of_mem _ u))
    exact ⟨v::l,congrArg₂ List.cons m e⟩

end Recognizer
end Cyclic
end Covering
