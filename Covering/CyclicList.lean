module

public import Covering.CyclicComplete

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) {n : ℕ} {w c : Sizes}

theorem order_rows (grid : validGrid I b w c n) :
    ∃ T, built I b w c n T ∧ includesGrid I b w c n T := by
  classical
  let H := {a : C M w c n // ∃ x, (eval I b w c n 0).holds x a}
  let : Fintype H := Fintype.ofFinite _
  have stages (u : Finset H) : ∃ p, built I b w c n p ∧ ∀ a ∈ u, row w c n a.val ∈ p := by
    induction u using Finset.induction_on with
    | empty =>
      refine ⟨[],?_,by simp⟩
      intro T _ p r q e
      simp at e
    | @insert a u _ ih =>
      obtain ⟨p,hp,h⟩ := ih
      obtain ⟨x,hx⟩ := a.property
      obtain ⟨q,hq,sub,m⟩ := ready_row I b grid _ hx p hp
      refine ⟨q,hq,?_⟩
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl|k
      · exact m
      exact sub (h _ k)
  obtain ⟨T,ht,h⟩ := stages Finset.univ
  have inc : includesGrid I b w c n T :=
    fun x a m => h ⟨a,x,m⟩ (Finset.mem_univ _)
  exact ⟨T,ht,inc⟩

theorem first_language (l) (a : C M w c (1+l)) :
    (row w c (1+l) a).L 0 = lang w c 0 (prefixRow M w c l a).data.2 := by
  induction l with
  | zero => exact row_l (n := 0) a
  | succ l ih =>
    exact (row_prev (n := 1+l) a (show 0 < 1+l by omega)).2.trans
      (ih (trim a))

theorem list_complete (l) (S : Set M) (h : Pointlike (positive b A l).compare I.μ S) :
    ∃ w c T, validGrid I b w c (1+l) ∧ includesGrid I b w c (1+l) T ∧
      built I b w c (1+l) T ∧ paths T S := by
  obtain ⟨w,c,_,pos,ok,pass⟩ := one_grid I b l
  rw [Nat.add_comm l 1] at pos ok pass
  have grid : validGrid I b w c (1+l) := ⟨ok,pass⟩
  obtain ⟨T,a,inc⟩ := order_rows I b grid
  obtain ⟨x,d,hd,q⟩ := semantic_complete I b w c l ok (pos 0 (by omega)) S h
  refine ⟨w,c,T,grid,inc,a,_,inc x d hd,?_⟩
  rw [first_language]
  exact q

theorem list_iff (l) (S : Set M) :
    Pointlike (positive b A l).compare I.μ S ↔
      ∃ T, accepted I b (l+1) T ∧ paths T S := by
  constructor
  · intro h
    obtain ⟨w,c,T,_,inc,k,q⟩ := list_complete I b l S h
    rw [Nat.add_comm l 1]
    exact ⟨T,fun _ _ _ e => forget I b (k T inc _ _ _ e),q⟩
  rintro ⟨T,k,q⟩
  exact query_sound I b k S q

/-- The right side has no truth or sufficiency premise. Every row and
every middle language must be drawn from the same finite grid. -/
def finiteList (w c : Sizes) (n : ℕ) (T : List (Row M)) :=
  ∀ p s q, T=p++s::q → recorded I b w c T p n s

theorem finite_iff (l) (S : Set M) :
    Pointlike (positive b A l).compare I.μ S ↔
      ∃ w c T, finiteList I b w c (l+1) T ∧ paths T S := by
  constructor
  · intro h
    obtain ⟨w,c,T,_,inc,k,q⟩ := list_complete I b l S h
    rw [Nat.add_comm l 1]
    exact ⟨w,c,T,k T inc,q⟩
  rintro ⟨w,c,T,k,q⟩
  exact query_sound I b (T := T) (fun p s z e => forget I b (k p s z e)) S q

theorem covering_iff_lists (l) {J : Type} (acc : Option J → Set M) :
    coversWords (hierarchy b A (l+1)) (I.label ⁻¹' acc none) (fun j => I.label ⁻¹' acc (some j)) ↔
    ¬∃ f : Option J → M, (∀ i, f i ∈ acc i) ∧
      ∃ w c T, finiteList I b w c (l+1) T ∧ paths T (range f) := by
  simp only [I.all_cover,finite_iff I b]

end
end Cyclic
end Covering
