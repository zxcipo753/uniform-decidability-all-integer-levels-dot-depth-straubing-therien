module

public import Covering.Strong
public import Covering.Reduction

@[expose] public section
open Set
namespace Covering
namespace Codes
set_option synthInstance.maxSize 16384
variable {X M A : Type} [Fintype X] [DecidableEq X]

def ordered (r : X → X → Bool) :=
  (∀ i, r i i=true) ∧ (∀ i j k, r i j=true → r j k=true → r i k=true)

instance : DecidablePred (ordered (X := X)) := fun _ => by unfold ordered; infer_instance

abbrev OrderCode (X : Type) := {r : X → X → Bool // ordered r}

variable [Fintype M] [DecidableEq M]

def frame (r : OrderCode X) (t : X → Col M → Bool) : Frame X (Color M) where
  rel i j := r.val i j=true
  refl := r.property.1
  trans := r.property.2 _ _ _
  allows i a := ∃ c, col c=a ∧ t i c=true

instance (r : OrderCode X) (t : X → Col M → Bool) : InspectFrame (frame r t) where
  edge i j := inferInstanceAs (Decidable (r.val i j=true))
  permission i c := decidable_of_iff (t i c=true) (by simp only [frame,col_bij.1.eq_iff,exists_eq_left])

omit [Fintype X] [DecidableEq X] in
theorem frame_onto (G : Frame X (Color M)) :
    ∃ r t, frame r t = G := by
  classical
  let r : OrderCode X := ⟨fun i j => decide (G.rel i j),
    fun i => decide_eq_true (G.refl i),fun _ _ _ h g =>
      decide_eq_true (G.trans (of_decide_eq_true h) (of_decide_eq_true g))⟩
  let t := fun i a => decide (G.allows i (col a))
  refine ⟨r,t,?_⟩
  have e : (frame r t).rel=G.rel := by funext i j; simp [r,frame]
  have k : (frame r t).allows=G.allows := by
    funext i a
    obtain ⟨b,rfl⟩ := col_bij.2 a
    simp only [frame,col_bij.1.eq_iff,t,decide_eq_true_eq,exists_eq_left]
  generalize frame r t = F at e k ⊢
  cases F
  cases G
  simp_all

variable [Monoid M]
variable (atoms : Set M) (alph : M → Set A)
  [DecidablePred (fun m => m ∈ atoms)] [∀ i j, Decidable (alph i=alph j)]

def positive (U : Finset M) (n : ℕ) : Bool :=
  decide (∃ m : Fin (n+1), ∃ r : OrderCode (Fin m.val), ∃ t : Fin m.val → Col M → Bool,
    strong (frame r t) atoms alph U n)

theorem positive_iff (U : Finset M) :
    (∃ n, positive atoms alph U n=true) ↔
    ∃ (m k : ℕ) (G : Frame (Fin m) (Color M)), m ≤ k ∧ strong G atoms alph U k := by
  simp only [positive,decide_eq_true_eq]
  constructor
  · rintro ⟨n,m,r,t,h⟩
    exact ⟨m.val,n,frame r t,Nat.le_of_lt_succ m.isLt,h⟩
  rintro ⟨m,k,G,hk,h⟩
  obtain ⟨r,t,rfl⟩ := frame_onto G
  exact ⟨k,⟨m,Nat.lt_succ_of_le hk⟩,r,t,h⟩

end Codes
namespace Free
namespace Input
open Codes

variable {A M : Type} [Fintype A] [Monoid M] [Fintype M] [DecidableEq M] (I : Input A M)

omit [DecidableEq M] in
theorem exact_fin :
    ∃ (n : ℕ) (G : Frame (Fin n) (Color M)) (σ : Word A → Fin n),
      (I.model.lo.frame I.model.colors).Exact G ∧ (∀ x, ∃ a, G.allows x a) ∧
      G.Weakening Color.below ∧ I.model.Projection G σ ∧
      (∀ x y, G.rel x y → G.rel y x → x=y) := by
  classical
  obtain ⟨X,fin,F,σ,ex,perm,w,p,anti⟩ := I.exact_preorder
  let _ := Fintype.ofFinite X
  let e := Fintype.equivFin X
  let G : Frame (Fin (Fintype.card X)) (Color M) :=
    ⟨fun i j => F.rel (e.symm i) (e.symm j),fun _ => F.refl _,F.trans,
      fun i => F.allows (e.symm i)⟩
  have push {i j} (h : F.rel i j) : G.rel (e i) (e j) := by simpa [G] using h
  have allow {i a} (h : F.allows i a) : G.allows (e i) a := by simpa [G] using h
  refine ⟨_,G,e ∘ σ,?_,fun i => perm _,fun h k => w h k,
    ⟨fun x y h => push (p.mono x y h),fun x y h k => congrArg e (p.same x y h k),
      fun x a h => allow (p.push x a h)⟩,fun i j h k => e.symm.injective (anti _ _ h k)⟩
  intro t
  rw [ex]
  constructor
  · rintro ⟨x,h⟩
    exact ⟨e x,F.map_above G e push allow _ _ h⟩
  rintro ⟨x,h⟩
  exact ⟨e.symm x,G.map_above F e.symm (fun h => h) (fun h => h) _ _ h⟩

omit [DecidableEq M] in
theorem strong_complete (U : Finset M) (hn : U.Nonempty)
    (hp : Pointlike alphabet.P₂.compare I.μ (U : Set M)) :
    ∃ (n k : ℕ) (G : Frame (Fin n) (Color M)), n ≤ k ∧ strong G I.model.atoms I.alph U k := by
  obtain ⟨n,G,σ,ex,perm,w,p,anti⟩ := I.exact_fin
  let k := n + bound (Fin n)
  refine ⟨n,k,G,Nat.le_add_right _ _,⟨σ 1⟩,Nat.le_add_left _ _,perm,w,anti,?_,hn,?_⟩
  · intro s a ha t ht inc
    obtain ⟨x,hx,hu⟩ := unfold_exact I.model.lo I.model.colors G
      (truth_closed I.model.D I.model.hi I.model.μ I.model.fibers) perm ex ha t inc
    exact ⟨_,I.full_table p k hx,by rw [decorated_size]; exact (tree_mem _ _).mp ht,hu⟩
  obtain ⟨x,hx⟩ := (point_Q (show (U : Set M).Nonempty from hn)).mp hp
  have ht := top_truth I.model.D I.model.hi I.model.μ I.model.mul I.model.fibers
    (I.model.upper_full (precision A)) x (E := I.model.Qval x) le_rfl
  exact ⟨_,_,I.full_table p k ht,hx⟩

end Input
end Free
end Covering
