module

public import Covering.CyclicCombine

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {M : Type} {r s : Row M} {n k l : ℕ} {F G : Forests M}

def movedBranch (s : Row M) (i : ℕ) (t : Br M i) :=
  ∃ u ∈ s.L i, Sync (change i) u t

theorem takeMoves (s : Row M) (i : ℕ) (b : List (Br M i)) :
    (∃ a, (∀ u ∈ a, u ∈ s.L i) ∧ List.Forall₂ (Sync (change i)) a b) ↔
      ∀ t ∈ b, movedBranch s i t := by
  induction b with
  | nil => exact ⟨by simp,fun _ => ⟨[],by simp,.nil⟩⟩
  | cons t b ih =>
    rw [List.forall_mem_cons]
    constructor
    · rintro ⟨_,h,m⟩
      cases m with
      | cons e k =>
        rw [List.forall_mem_cons] at h
        exact ⟨⟨_,h.1,e⟩,ih.mp ⟨_,h.2,k⟩⟩
    rintro ⟨⟨a,ha,p⟩,z⟩
    obtain ⟨d,hd,g⟩ := ih.mpr z
    exact ⟨a::d,List.forall_mem_cons.mpr ⟨ha,hd⟩,.cons p g⟩

theorem responds_succ (D : Br M k) :
    responds r s k (l+1) D F ↔ responds r s k l D F ∧
      ∀ t ∈ F (k+2+l), movedBranch s (k+2+l) t := by
  let i := k+2+l
  constructor
  · rintro ⟨_,h,H,d,rfl⟩
    rw [joinAt] at h
    exact ⟨⟨load s H i,h.1,H,fun j hj => d j (by omega),rfl⟩,
      (takeMoves _ _ _).mp ⟨H i,d i (by omega),h.2⟩⟩
  rintro ⟨⟨_,z,H,d,rfl⟩,h⟩
  obtain ⟨a,ha,m⟩ := (takeMoves _ _ _).mpr h
  let G := Function.update H i a
  have prev : ∀ j < i, G j=H j := fun _ hj => Function.update_of_ne hj.ne ..
  have eq : G i=a := Function.update_self ..
  refine ⟨load s G (i+1),?_,G,?_,rfl⟩
  · rw [joinAt]
    change joinAt k D l (load s G i) (load r F i) ∧ List.Forall₂ (Sync (change i)) (G i) (F i)
    rw [eq,load_eq (r := s) (s := s) rfl (fun _ _ => rfl) prev]
    exact ⟨z,m⟩
  intro j hj t ht
  rcases Nat.lt_or_eq_of_le (show j ≤ i by omega) with p|rfl
  · exact d _ p _ ((prev j p) ▸ ht)
  exact ha _ (eq ▸ ht)

def response (r s : Row M) (k l : ℕ) (F : Forests M) :=
  (load r F (k+2)).2 ∈ s.L (k+1) ∧
  ∀ i, k+2 ≤ i → i < k+2+l → ∀ t ∈ F i, movedBranch s i t

theorem response_iff (D : Br M k) : responds r s k l D F ↔
    acceptsChild s k D ∧ response r s k l F := by
  induction l with
  | zero =>
    rw [responds_zero]
    exact and_congr_right fun _ => ⟨fun h => ⟨h,by intros; omega⟩,And.left⟩
  | succ l ih =>
    rw [responds_succ,ih]
    constructor
    · rintro ⟨⟨a,b,c⟩,e⟩
      refine ⟨a,b,?_⟩
      intro i hi lt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with j|rfl
      · exact c i hi j
      exact e
    rintro ⟨a,b,c⟩
    exact ⟨⟨a,b,fun i h p => c i h (by omega)⟩,c _ (by omega) (by omega)⟩

variable [Monoid M] [Finite M] {w c : Sizes}

theorem old_tree_mono (r : Row M) (e : contained F G (k+2+l))
    (a : C M w c (k+2)) (p : (load r G (k+2)).2 ∈ (row w c (k+2) a).L (k+1)) :
    (load r F (k+2)).2 ∈ (row w c (k+2) a).L (k+1) := by
  rw [row_l] at p ⊢
  obtain ⟨u,hu,h⟩ := p
  refine ⟨u,hu,?_⟩
  have step (t : Test (sorts M w c (k+1)))
      (m : Weak (choiceAt (serves w c (k+1))) (Tree.node (load r G (k+1)) (G (k+1))) t) :
      Weak (choiceAt (serves w c (k+1))) (Tree.node (load r F (k+1)) (F (k+1))) t := by
    induction t using Tree.pieces_induction with
    | _ b d _ ih =>
      cases m with
      | skip g y => exact .skip g (ih _ g y)
      | hit g y =>
        obtain ⟨z,hz,kz⟩ := g
        exact .hit ⟨z,hz,(read_iff _ _ _).mp (takeLoad ((read_iff _ _ _).mpr kz)
          (fun j hj => e j (by omega)))⟩ (fun t ht => y _ (e _ (by omega) ht))
  exact step u h

theorem row_cut (s : Row M) (a : C M w c (k+2+l)) (h : s=row w c (k+2+l) a) :
    s.L (k+1)=(row w c (k+2) (cut (k+2) l a)).L (k+1) :=
  h ▸ (cut_top (k+2) l a).2.2 _ (by omega)

theorem uniform_response {T : List (Row M)} {Z : Set (Br M k)}
    (rep : ∀ s ∈ T, ∃ a : C M w c (k+2+l), s=row w c (k+2+l) a) :
    upper T k l r Z ↔ ∀ D ∈ Z, ∃ s ∈ T, acceptsChild s k D ∧
      ∀ F, valid r F (k+2+l) → response r s k l F := by
  constructor
  · intro h D hD
    have one : ∃ s ∈ T, ∀ F, valid r F (k+2+l) → responds r s k l D F := by
      apply singleChoice (V := fun s => responds r s k l D) {s | s ∈ T} T.finite_toSet
      · intro s hs F G e g
        obtain ⟨a,p⟩ := rep s hs
        rw [response_iff] at g ⊢
        obtain ⟨x,y,z⟩ := g
        refine ⟨x,?_,fun i m b t ht => z i m b t (e i b ht)⟩
        rw [row_cut s a p] at y ⊢
        exact old_tree_mono _ e _ y
      intro F d
      obtain ⟨a,j,s,m,u⟩ := h D hD _ ⟨F,d,rfl⟩
      exact ⟨s,m,a,j,u⟩
    obtain ⟨s,hs,u⟩ := one
    exact ⟨s,hs,((response_iff D).mp (u (fun _ => []) (by simp [valid]))).1,
      fun F d => ((response_iff D).mp (u F d)).2⟩
  rintro h D hD _ ⟨F,d,rfl⟩
  obtain ⟨s,hs,g,u⟩ := h D hD
  obtain ⟨a,j,p⟩ := (response_iff D).mpr ⟨g,u F d⟩
  exact ⟨a,j,s,hs,p⟩

end
end Cyclic
end Covering
