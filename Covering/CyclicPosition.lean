module

public import Covering.CyclicResponse

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {M : Type} {r s : Row M} {n k l : ℕ} {F : Forests M}

def just (i : ℕ) (t : Br M i) : Forests M := Function.update (fun _ => []) i [t]

theorem just_valid {i : ℕ} {t : Br M i} (m : t ∈ r.L i) : valid r (just i t) n := by
  intro j _ u hu
  by_cases e : j=i
  · subst j
    simp only [just,Function.update_self,List.mem_singleton] at hu
    exact hu.symm ▸ m
  simp [just,e] at hu

theorem just_mem (i : ℕ) (t : Br M i) : t ∈ just i t i := by simp [just]

variable [Monoid M] [Finite M] {w c : Sizes}

abbrev Place (M : Type) [Monoid M] [Finite M] (w c : Sizes) (n : ℕ) :=
  Test (sorts M w c n) × C M w c n

def places (E : D (sorts M w c n) (w n)) : Set (Place M w c n) :=
  {p | (∃ u ∈ E.val, p.1 ∈ u.pieces) ∧ p.2 ∈ p.1.root}

theorem finite_places (E : D (sorts M w c n) (w n)) : (places E).Finite := by
  have f : E.val.Finite := (finite_trees (w n)).subset fun _ m => (E.property.1 _ m).1
  have p := f.biUnion fun t _ => Tree.pieces_finite t
  exact (p.prod (Set.finite_univ (α := C M w c n))).subset fun _ h =>
    ⟨mem_iUnion₂.mpr (by obtain ⟨i,a,b⟩ := h.1; exact ⟨i,a,b⟩),mem_univ _⟩

def atPlace (r : Row M) (n : ℕ) (F : Forests M) (p : Place M w c n) :=
  supports (row w c n p.2) n (load r F n) ∧
    ∀ t ∈ F n, Weak (choiceAt (serves w c n)) t p.1

theorem atPlace_iff (E : D (sorts M w c n) (w n)) :
    (load r F (n+1)).2 ∈ lang w c n E ↔ ∃ p ∈ places E, atPlace r n F p := by
  constructor
  · rintro ⟨u,hu,m⟩
    have step (v) (h : Weak (choiceAt (serves w c n)) (Tree.node (load r F n) (F n)) v) :
        ∃ p : Place M w c n, p.1 ∈ v.pieces ∧ p.2 ∈ p.1.root ∧ atPlace r n F p := by
      induction v using Tree.pieces_induction with
      | _ a b _ ih =>
        cases h with
        | skip j e =>
          obtain ⟨p,g,k⟩ := ih _ j e
          exact ⟨p,by rw [Tree.pieces]; exact mem_insert_of_mem _ (mem_iUnion₂.mpr ⟨_,j,g⟩),k⟩
        | hit e childs =>
          obtain ⟨x,hx,g⟩ := e
          exact ⟨(.node a b,x),Presentation.piece_self _,hx,(read_iff _ _ _).mpr g,childs⟩
    obtain ⟨p,h,d,k⟩ := step u m
    exact ⟨p,⟨⟨u,hu,h⟩,d⟩,k⟩
  rintro ⟨⟨⟨a,b⟩,x⟩,⟨⟨u,hu,h⟩,hx⟩,s,g⟩
  exact ⟨u,hu,Presentation.piece_skip h (.hit ⟨x,hx,(read_iff _ _ _).mp s⟩ g)⟩

def fitsOld (r : Row M) (n : ℕ) (p : Place M w c n) :=
  let s := row w c n p.2
  s.m=r.m ∧ agree s r n ∧ (∀ i < n, r.L i ⊆ s.L i) ∧
    ∀ t ∈ r.L n, Weak (choiceAt (serves w c n)) t p.1

theorem common_place (E : D (sorts M w c (k+1)) (w (k+1))) :
    (∀ F, valid r F (k+2+l) → (load r F (k+2)).2 ∈ lang w c (k+1) E) ↔
      ∃ p ∈ places E, fitsOld r (k+1) p := by
  constructor
  · intro h
    have m := singleChoice (n := k+2+l) (r := r) (V := fun p F => atPlace r (k+1) F p)
      _ (finite_places E)
      (fun _ _ _ _ e q => ⟨takeLoad q.1 (fun i hi => e i (by omega)),
        fun _ d => q.2 _ (e _ (by omega) d)⟩)
      (fun F d => (atPlace_iff E).mp (h F d))
    obtain ⟨p,hp,z⟩ := m
    have u := supports_load (z (fun _ => []) (by simp [valid])).1
    exact ⟨p,hp,u.1,u.2.1,fun i hi t ht =>
      (supports_load (z _ (just_valid ht)).1).2.2 i hi _ (just_mem i t),
      fun t ht => (z _ (just_valid ht)).2 t (just_mem _ _)⟩
  rintro ⟨p,hp,a,b,d,e⟩ F g
  apply (atPlace_iff E).mpr
  exact ⟨p,hp,⟨F,fun i hi _ m => d i hi (g _ (by omega) _ m),
    load_eq a b (fun _ _ => rfl)⟩,fun _ m => e _ (g _ (by omega) _ m)⟩

theorem response_test (a : C M w c (k+2+l)) (eq : s=row w c (k+2+l) a) :
    (∀ F, valid r F (k+2+l) → response r s k l F) ↔
      (∃ p ∈ places (w := w) (c := c) (n := k+1) (cut (k+2) l a).data.2,
        fitsOld r (k+1) p) ∧
      ∀ i, k+2 ≤ i → i < k+2+l → ∀ t ∈ r.L i, movedBranch s i t := by
  have e := (row_cut s a eq).trans (row_l _)
  rw [← common_place (l := l)]
  constructor
  · intro h
    exact ⟨fun F d => e ▸ (h F d).1,fun i le lt t ht =>
      (h _ (just_valid ht)).2 i le lt t (just_mem _ _)⟩
  rintro ⟨v,u⟩ F d
  exact ⟨e.symm ▸ v F d,fun i le lt t ht => u i le lt t (d i lt t ht)⟩

end
end Cyclic
end Covering
