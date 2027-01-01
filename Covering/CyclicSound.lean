module

public import Covering.CyclicRules

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) {n : ℕ} {p T : List (Row M)}
  {s : Row M} {F : Forests M}

def earlier (p : List (Row M)) (n) (s : Row M) (F : Forests M) :=
  ∀ r ∈ p, ∀ G, valid r G n → rank n (load r G n) ≤ rank n (load s F n) →
    ∃ x, Grid.realizes I b n 0 x (load r G n)

theorem prior_good (early : earlier I b p n s F) (r) (m : r ∈ p)
    (eq : agree r s n ∨ ∃ k < n, raiseAt r s k) : ∃ x, good I b n r F x := by
  have all (G) (v : valid r G n) (sub : inside G F n) :
      ∃ x, x ∈ (univ : Set (Word A)) ∧ Grid.realizes I b n 0 x (load r G n) := by
    have e : rank n (load r G n) ≤ rank n (load s F n) := by
      rcases eq with a|⟨k,h,q⟩
      · exact copies a sub
      exact (promote h q sub).le
    obtain ⟨x,h⟩ := early r m G v e
    exact ⟨x,mem_univ _,h⟩
  obtain ⟨x,_,h⟩ := common I b (P := fun x => x ∈ univ) isClosed_univ all
  exact ⟨x,h⟩

theorem rule_sound (rule : Rule I b T p n s) (ih : smaller I b T n s F)
    (early : earlier I b p n s F) : ∃ x, good I b n s F x := by
  cases rule with
  | atom h => exact atom_step I b h ih
  | weaken m e eq inc =>
    obtain ⟨x,h⟩ := prior_good I b early _ m eq
    exact ⟨x,h.1.trans e.symm,fun i hi t ht => h.2 i hi t (inc i hi ht)⟩
  | product m u f g law =>
    obtain ⟨x,hx⟩ := prior_good I b early _ m (.inl f)
    obtain ⟨y,hy⟩ := prior_good I b early _ u (.inl g)
    exact ⟨_,good_mul I b law hx hy⟩
  | @low k r s Z m _ ins side =>
    have old := prior_good I b early _ m (.inr ⟨k,by omega,ins.grades⟩)
    exact use_blocks I b (by omega) ins old (lower_middle I b side ih old)
  | @high k l r s Z m _ ins side =>
    have old := prior_good I b early _ m (.inr ⟨k,by omega,ins.grades⟩)
    exact use_blocks I b (by omega) ins old (upper_middle I b ins side ih)

def key (n : ℕ) (p : List (Row M)) (s : Row M) (F : Forests M) :=
  toLex (rank n (load s F n),p.length)

/-- Arbitrary permissions are allowed here. Regularity is needed to
check the list effectively, but plays no role in soundness. -/
theorem all_rules (ok : accepted I b n T) :
    ∀ p s q, T=p++s::q → ∀ F, ∃ x, good I b n s F x := by
  suffices ∀ w : (scale n).T ×ₗ ℕ, ∀ p s q, T=p++s::q →
      ∀ F, key n p s F=w → ∃ x, good I b n s F x from
    fun p s q e F => this _ p s q e F rfl
  intro w
  have wf : WellFounded ((· < ·) : ((scale n).T ×ₗ ℕ) → _ → Prop) := wellFounded_lt
  induction w using WellFounded.induction wf with
  | h w ih =>
    rintro p s q e F rfl
    apply rule_sound I b (ok _ _ _ e)
    · rintro a ⟨r,m,G,v,rfl⟩ lt
      obtain ⟨u,t,eq⟩ := List.append_of_mem m
      have less : key n u r G < key n p s F := Prod.Lex.left _ _ lt
      obtain ⟨x,h⟩ := ih _ less u r t eq G rfl
      exact ⟨x,good_load I b h v⟩
    intro r m G v le
    obtain ⟨u,t,rfl⟩ := List.append_of_mem m
    have less : key n u r G < key n (u++r::t) s F := by
      apply Prod.Lex.lt_iff.mpr
      exact le.lt_or_eq.imp_right fun h => ⟨h,show u.length < (u++r::t).length by simp⟩
    obtain ⟨x,h⟩ := ih _ less u r (t++s::q) (by simpa only [List.append_assoc,List.cons_append] using e) G rfl
    exact ⟨x,good_load I b h v⟩

/-- Proposition 3.1, without the query. -/
theorem realization (ok : accepted I b n T) (a : Req M n) (h : listed T n a) :
    ∃ x, Grid.realizes I b n 0 x a := by
  obtain ⟨r,m,F,v,rfl⟩ := h
  obtain ⟨p,q,e⟩ := List.append_of_mem m
  obtain ⟨x,hx⟩ := all_rules I b ok p r q e F
  exact ⟨x,good_load I b hx v⟩

def paths (T : List (Row M)) (S : Set M) :=
  ∃ r ∈ T, ∀ i ∈ S, ∀ s : List M, (∀ z ∈ s, z ∈ S) → Grid.path i s ∈ r.L 0

theorem query_sound {l} (ok : accepted I b (l+1) T) (S : Set M) (h : paths T S) :
    Pointlike (positive b A l).compare I.μ S := by
  obtain ⟨r,m,u⟩ := h
  obtain ⟨p,q,e⟩ := List.append_of_mem m
  rw [I.all_chains]
  intro t ht
  cases t with
  | nil => exact ⟨1,trivial⟩
  | cons i t =>
    let F : Forests M := fun k => match k with
      | 0 => [Grid.path i t]
      | _+1 => []
    obtain ⟨x,hx⟩ := all_rules I b ok p r q e F
    have g := hx.2 0 (by omega) _ (u i (ht i List.mem_cons_self) t
      (fun z hz => ht z (List.mem_cons_of_mem _ hz))) (small_mem (F := F) List.mem_cons_self)
    unfold holds levelAt at g
    rw [show l+1-(0+1)=l by omega] at g
    exact ⟨x,path_spells I b l x i t g⟩

end
end Cyclic
end Covering
