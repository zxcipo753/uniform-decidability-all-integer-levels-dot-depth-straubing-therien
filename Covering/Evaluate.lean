module

public import Covering.Permission

@[expose] public section
open Set
namespace Covering
namespace Codes
set_option synthInstance.maxSize 16384
set_option maxHeartbeats 900000
variable {M A X : Type} [Monoid M] [Fintype M] [DecidableEq M] {k : ℕ}
variable (atoms : Set M) (alph : M → Set A) (G : Frame X (Color M))

def stable (a : Col M) (L : Down M k) :=
  a.1*a.1=a.1 ∧ fam a.2.1*fam a.2.1=fam a.2.1 ∧ prod L L=L

instance (a : Col M) (L : Down M k) : Decidable (stable a L) := by
  unfold stable
  infer_instance

theorem stable_iff (a : Col M) (L : Down M k) :
    stable a L ↔ (col a).label*(col a).label=(col a).label ∧
      (col a).upper*(col a).upper=(col a).upper ∧ timesLower (down L) (down L)=down L := by
  rw [← down_prod,down_inj.eq_iff]
  rfl

def move (T : Color M → Lower M → Prop) (a : Col M) (L : Down M k) :=
  (∃ m ∈ atoms, atomColor m (col a) ∧ allColors (down L) (atomColor m)) ∨
  (∃ b c : Col M, ∃ P Q : Down M k, T (col b) (down P) ∧ T (col c) (down Q) ∧
    Color.product (col a) (col b) (col c) ∧ prod P Q=L) ∨
  (∃ b : Col M, ∃ P : Down M k, T (col b) (down P) ∧ a.1=b.1 ∧ b.2.2 ≤ a.2.2 ∧
    fam a.2.1 ≤ fam b.2.1 ∧ down L ⊆ down P) ∨
  (∃ P Z : Down M k, T (col a) (down P) ∧ stable a P ∧
    (∀ t ∈ down Z, ∃ s, maps G s t) ∧
    allColors (down Z) (fun b => alph b.label=alph (col a).label) ∧ prod (prod P Z) P=L) ∨
  (∃ b : Col M, ∃ Z : Fam M, T (col b) (down L) ∧ stable b L ∧ joint G (col b) (down L) (fam Z) ∧
    a.1=b.1 ∧ fam a.2.1=fam b.2.1*fam Z*fam b.2.1 ∧ a.2.2.val=b.2.2.val+1)

theorem move_iff (T : Color M → Lower M → Prop)
    (hv : ∀ b N, T b N → valid k N) (a : Col M) (L : Down M k) :
    move atoms alph G T a L ↔ Derive atoms alph G k T (col a) (down L) := by
  constructor
  · rintro (⟨m,hm,h,hc⟩|⟨b,c,P,Q,h,g,e,rfl⟩|⟨b,P,h,e,i,j,g⟩|
      ⟨P,Z,h,s,f,u,rfl⟩|⟨b,Z,h,s,j,e,i,l⟩)
    · exact .atom hm h L.property hc
    · rw [down_prod]
      exact .mul h g e
    · exact .relax h e i j L.property g
    · obtain ⟨m,n,o⟩ := (stable_iff _ _).mp s
      rw [down_prod,down_prod]
      exact .lower h m n o Z.property f u
    obtain ⟨m,n,o⟩ := (stable_iff _ _).mp s
    have hs : (col b).level.val + 1 < H M + 1 := by
      change b.2.2.val+1 < _
      rw [← l]
      exact (col a).level.isLt
    have he : col a = ⟨(col b).label,(col b).upper * fam Z * (col b).upper,
        ⟨(col b).level.val+1,hs⟩⟩ := by
      simp only [col,Color.mk.injEq,Fin.ext_iff]
      exact ⟨e,i,l⟩
    rw [he]
    exact .upper h m n o j hs
  intro h
  generalize ea : col a = x at h
  generalize eL : down L = N at h
  cases h with
  | atom hm h _ hc => subst x N; exact Or.inl ⟨_,hm,h,hc⟩
  | @mul _ b c P Q h g e =>
    obtain ⟨b',rfl⟩ := col_bij.2 b
    obtain ⟨c',rfl⟩ := col_bij.2 c
    obtain ⟨P',rfl⟩ := down_onto (hv _ _ h)
    obtain ⟨Q',rfl⟩ := down_onto (hv _ _ g)
    subst x
    exact Or.inr (Or.inl ⟨b',c',P',Q',h,g,e,down_inj ((down_prod P' Q').trans eL.symm)⟩)
  | @relax b _ P _ h e i j _ g =>
    obtain ⟨b',rfl⟩ := col_bij.2 b
    obtain ⟨P',rfl⟩ := down_onto (hv _ _ h)
    subst x N
    exact Or.inr (Or.inr (Or.inl ⟨b',P',h,e,i,j,g⟩))
  | @lower _ P Z h m n o z f u =>
    obtain ⟨P',rfl⟩ := down_onto (hv _ _ h)
    obtain ⟨Z',rfl⟩ := down_onto z
    subst x
    refine Or.inr (Or.inr (Or.inr (Or.inl ⟨P',Z',h,(stable_iff _ _).mpr ⟨m,n,o⟩,f,u,?_⟩)))
    apply down_inj
    rw [down_prod,down_prod,eL]
  | @upper b _ Z h m n o j _ =>
    obtain ⟨b',rfl⟩ := col_bij.2 b
    obtain ⟨Z',rfl⟩ := fam_bij.2 Z
    subst N
    simp only [col,Color.mk.injEq,Fin.ext_iff] at ea
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b',Z',h,(stable_iff _ _).mpr ⟨m,n,o⟩,j,ea⟩)))

variable [Fintype X] [InspectFrame G] [DecidablePred (fun m => m ∈ atoms)]
  [d : ∀ m n, Decidable (alph m=alph n)]

instance moveD (T : Color M → Lower M → Prop)
    [∀ (b : Col M) (N : Down M k), Decidable (T (col b) (down N))]
    (a : Col M) (L : Down M k) : Decidable (move atoms alph G T a L) := by
  unfold move
  infer_instance

def stageD : ∀ n (a : Col M) (L : Down M k),
    Decidable (closureStage atoms alph G k n (col a) (down L))
  | 0, _, _ => by rw [closureStage]; exact isFalse id
  | n+1, a, L => by
    let T := closureStage atoms alph G k n
    letI : ∀ (b : Col M) (N : Down M k), Decidable (T (col b) (down N)) := stageD n
    rw [closureStage]
    exact decidable_of_iff (T (col a) (down L) ∨ move atoms alph G T a L)
      (or_congr_right (move_iff atoms alph G T
        (fun _ _ h => table_valid (stage_sound atoms alph G k n h)) a L))

instance tableD (a : Col M) (L : Down M k) :
    Decidable (Table atoms alph G k (col a) (down L)) := by
  letI := stageD atoms alph G (recordBound M k) a L
  exact decidable_of_iff (closureStage atoms alph G k (recordBound M k) (col a) (down L))
    (by rw [record_eq]; exact (saturation_bound atoms alph G k _ _).symm)

end Codes
end Covering
