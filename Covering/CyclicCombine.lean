module

public import Covering.CyclicQuery

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {M X Y : Type} {r s : Row M} {n k l : ℕ} {F G : Forests M}

def contained (F G : Forests M) (n : ℕ) := ∀ i < n, F i ⊆ G i

theorem singleChoice {V : X → Forests M → Prop} (a : Set X) (fin : a.Finite)
    (closed : ∀ x ∈ a, ∀ F G, contained F G n → V x G → V x F)
    (every : ∀ F, valid r F n → ∃ x ∈ a, V x F) :
    ∃ x ∈ a, ∀ F, valid r F n → V x F := by
  classical
  by_contra! h
  have bad (s : Set X) (sub : s ⊆ a) (f : s.Finite) :
      ∃ F, valid r F n ∧ ∀ x ∈ s, ¬ V x F := by
    induction s, f using Set.Finite.induction_on with
    | empty => exact ⟨fun _ => [],by simp [valid],by simp⟩
    | @insert x t _ _ ih =>
      obtain ⟨F,p,d⟩ := h x (sub (mem_insert _ _))
      obtain ⟨G,q,e⟩ := ih (fun _ m => sub (mem_insert_of_mem _ m))
      refine ⟨fun i => F i ++ G i,?_,?_⟩
      · intro i hi u hu
        exact (List.mem_append.mp hu).elim (p i hi u) (q i hi u)
      intro y hy m
      rcases hy with rfl|z
      · exact d (closed _ (sub (mem_insert _ _)) _ _ (fun _ _ _ k => List.mem_append_left _ k) m)
      exact e y z (closed _ (sub (mem_insert_of_mem _ z)) _ _
        (fun _ _ _ k => List.mem_append_right _ k) m)
  obtain ⟨F,p,q⟩ := bad a Subset.rfl fin
  obtain ⟨x,hx,m⟩ := every F p
  exact q x hx m

theorem supports_load (h : supports s n (load r G n)) :
    s.m=r.m ∧ agree s r n ∧ valid s G n := by
  obtain ⟨H,d,e⟩ := h
  have each (i) (p : i < n) : H i=G i ∧ s.g i=r.g i := by
    clear d
    induction n with
    | zero => omega
    | succ n ih =>
      have f : s.g n=r.g n ∧ load s H n=load r G n ∧ H n=G n := by
        exact ⟨congrArg (fun a : Req M (n+1) => a.1) e,
          congrArg (fun a : Req M (n+1) => a.2.root) e,congrArg (fun a : Req M (n+1) => a.2.kids) e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ p) with lt|rfl
      · exact ih f.2.1 lt
      exact ⟨f.2.2,f.1⟩
  have label (s : Row M) (H) (n) : Cyclic.label n (load s H n)=s.m := by
    induction n with
    | zero => rfl
    | succ n ih => exact ih
  have a := (label s H n).symm.trans ((congrArg (Cyclic.label n) e).trans (label r G n))
  exact ⟨a,fun i p => (each i p).2,fun i p t ht => d i p _ ((each i p).1.symm ▸ ht)⟩

theorem takeLoad (h : supports s n (load r G n)) (m : contained F G n) :
    supports s n (load r F n) := by
  obtain ⟨e,a,d⟩ := supports_load h
  exact ⟨F,fun i p t ht => d i p _ (m i p ht),load_eq e a (fun _ _ => rfl)⟩

def acceptsChild (s : Row M) (k : ℕ) (D : Br M k) :=
  ∃ g, supports s (k+1) (g,D)

def responds (r s : Row M) (k l : ℕ) (D : Br M k) (F : Forests M) :=
  ∃ a, joinAt k D l a (load r F (k+2+l)) ∧ supports s (k+2+l) a

theorem responds_zero (D : Br M k) :
    responds r s k 0 D F ↔ acceptsChild s k D ∧ (load r F (k+2)).2 ∈ s.L (k+1) := by
  constructor
  · rintro ⟨a,h,H,d,rfl⟩
    obtain ⟨g,e⟩ := h
    change Tree.node (load s H (k+1)) (H (k+1)) = _ at e
    obtain ⟨f,q⟩ := Tree.node.inj e
    exact ⟨⟨g,H,fun i hi => d i (by omega),f⟩,d _ (by omega) _ (q.symm ▸ List.mem_cons_self)⟩
  rintro ⟨⟨g,H,d,p⟩,h⟩
  let G := Function.update H (k+1) [(load r F (k+2)).2]
  have prev : ∀ i < k+1, G i=H i := fun _ hi => Function.update_of_ne hi.ne ..
  have eq : G (k+1)=[(load r F (k+2)).2] := Function.update_self ..
  refine ⟨load s G (k+2),⟨g,?_⟩,G,?_,rfl⟩
  · change Tree.node (load s G (k+1)) (G (k+1)) = _
    rw [eq,load_eq (r := s) (s := s) rfl (fun _ _ => rfl) prev,p]
    rfl
  intro i hi t ht
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with z|rfl
  · exact d _ z _ ((prev i z) ▸ ht)
  rw [eq] at ht
  exact (List.mem_singleton.mp ht).symm ▸ h

end
end Cyclic
end Covering
