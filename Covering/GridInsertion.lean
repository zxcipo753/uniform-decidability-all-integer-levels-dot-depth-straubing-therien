module

public import Covering.GridJoin

@[expose] public section
open Set Topology
namespace Covering
namespace Grid
open Classes Free Representatives Rooted

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (n l : ℕ) (w c : Sizes)

/-- n indices strictly above the insertion. l indices strictly below
the retained predecessor. The old request has one more root grade
at each of these l indices. -/
noncomputable def oldRow (p : Word A) (a : Col (sorts M w c (n+1))) :=
  extend I b (n+2) w c p
    ⟨(a.tag,Fin.last _),(a.data,piAt I b w c (n+1) l p)⟩ l 0

theorem old_true (ok : sufficient M w c (n+2+l)) (p) (a)
    (ha : (eval I b w c (n+1) (l+1)).holds p a) :
    (eval I b w c (n+2+l) 0).holds p (oldRow I b n l w c p a) := by
  apply extend_true _ _ _ _ _ _ _ _ _ ok
  rw [Nat.zero_add]
  exact all_attachments I b w c _ _ p a ha (Fin.last _) (ok _ (by omega))

/-- This implication holds for every true upper color, including the
idempotent colors below the cap used for insertion. -/
def passes := ∀ (p : Word A) (a : Col (sorts M w c (n+1))),
  (eval I b w c (n+1) (l+1)).holds p a →
  ∀ (D : Tree (Req M n)) (R : Req M (n+2+l)),
    branch I b w c n (l+1) p D → serves w c (n+2+l) (oldRow I b n l w c p a) R →
    ∃ y Q, moved (n+2) (joinedRoot (n+1) (c n,D)) l Q R ∧
      supported I b w c (n+2+l) 0 y Q

local notation "T" => positive b A l

def suitable (O : Space (T) → Set (Space (T))) :=
  (∀ z, O z ∈ 𝓝 z) ∧ ∀ x y, point (T) x ∈ O (point (T) y) → carry I b (n+2) x y l 0

theorem pass_centers (ok : sufficient M w c (n+2+l)) (O K)
    (lower : suitable I b n l O)
    (centers : centersFor (T) (eval I b w c (n+1) (l+1)) O K)
    (wide : K ≤ w (n+1)) : passes I b n l w c := by
  intro p a ha D R hD hR
  have prev : sufficient M w c (n+2) := fun i hi => ok i (by omega)
  obtain ⟨v,e,z,hz,k⟩ := middle I b n (l+1) w c (previous_grid prev) p D hD
  have same := (Classes.eq (T) _ _).mpr (previous e)
  obtain ⟨C,Z,P,eqC,_,root,cover⟩ := centers
  obtain ⟨u,hu,inO,incl,sub,fit⟩ := cover (point (T) p)
  have here : z ∈ (C u).val := incl (by rw [eqC]; exact ⟨v,same.symm,hz⟩)
  rw [eqC] at here
  obtain ⟨y,rfl,g⟩ := here
  obtain ⟨atY,top,eqn⟩ := root _ hu
  let mid : Req M (n+1) := (c n,D)
  have sup : supported I b w c (n+1) (l+1) y mid := ⟨z,g,k⟩
  refine ⟨y,reattach I b (n+2) w c p y _ l 0 ok (lower.2 p y inO) _ ?_ R hR⟩
  rw [Nat.zero_add]
  exact keep_root I b (n+1) l w c prev p y C eqC _ atY top eqn incl sub (fit _ wide)
    mid sup a ha

/-- Proposition B.2. The upper truth data determine the center maximum.
Any sufficient completion with the same upper widths and caps works. -/
theorem any_completion (O K) (lower : suitable I b n l O)
    (centers : centersFor (T) (eval I b w c (n+1) (l+1)) O K) :
    ∀ v d, agrees (n+1) w v → agrees (n+1) c d →
      K ≤ v (n+1) → sufficient M v d (n+2+l) → passes I b n l v d := by
  intro v d e f h ok
  exact pass_centers I b n l v d ok O K lower
    (same_centers I b (n+1) l e f O K centers) h

/-- Lemma 9.1, with the explicit choice of the maximum from Appendix B. -/
theorem uniform_width (ok : sufficient M w c (n+1)) :
    ∃ K O, suitable I b n l O ∧ centersFor (T) (eval I b w c (n+1) (l+1)) O K ∧
    ∀ v d, agrees (n+1) w v → agrees (n+1) c d →
      K ≤ v (n+1) → sufficient M v d (n+2+l) → passes I b n l v d := by
  obtain ⟨O,h⟩ := lower_neighborhoods I b (n+2) l
  obtain ⟨K,z⟩ := choose_centers (T) _ (nonempty_at I b w c (n+1) (l+1) ok) O h.1
  exact ⟨K,O,h,z,any_completion I b n l w c O K h z⟩

end Grid
end Covering
