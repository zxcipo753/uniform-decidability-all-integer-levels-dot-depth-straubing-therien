module

public import Covering.CyclicRowTests

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000


abbrev Pos (M : Type) [Fintype M] [DecidableEq M] (K n : ℕ) := (layer M K n).Pos K

namespace Book

variable (r s : Book M K) (k l : ℕ)

def offers (s : Book M K) (n : ℕ) (p : Pos M K n × Code M K n) :=
  (∃ i ∈ s.L n, p.1.val ∈ i.val.pieces) ∧ p.2 ∈ p.1.val.root

instance (s : Book M K) (n : ℕ) (p : Pos M K n × Code M K n) : Decidable (s.offers n p) := by
  letI := fun u : Tree (Finset (Code M K n)) => partD p.1.val u
  unfold offers
  infer_instance

def atOne (r : Book M K) (n : ℕ) (p : Pos M K n × Code M K n) (F : Forests M) :=
  supports (read n p.2).row n (load r.row F n) ∧
  ∀ t ∈ F n, t ∈ Lang (M := M) (K := K) (n := n) {p.1}

omit [Monoid M]
theorem one_iff (F : Forests M) :
    (load r.row F (n+1)).2 ∈ s.row.L n ↔ ∃ p, s.offers n p ∧ r.atOne n p F := by
  let D := layer M K n
  have one (t : Br M n) (a : Pos M K n) :
      t ∈ Lang (M := M) (K := K) (n := n) {a} ↔ a ∈ (D.machine K).start D.read t := by
    change (∃ i ∈ ({a} : Plan M K n), i ∈ (D.machine K).start D.read t) ↔ _
    simp
  change (∃ i ∈ s.L n, i ∈ (D.machine K).start D.read (.node (load r.row F n) (F n))) ↔ _
  have st (i : D.Pos K) := (D.machine K).start_iff D.read
    (Tree.node (load r.row F n) (F n)) i
  simp only [st,Tree.root,Tree.kids]
  have place (z : Finset D.B) (i q : D.Pos K) :
      (D.machine K).places z i q = true ↔
        q.val ∈ i.val.pieces ∧ ∃ b ∈ q.val.root, b ∈ z := by
    simp only [Device.machine,templateGrammar,decide_eq_true_eq]
  simp only [place]
  constructor
  · rintro ⟨i,hi,q,⟨m,b,hb,e⟩,c⟩
    exact ⟨(q,b),⟨⟨i,hi,m⟩,hb⟩,(read_spec _ _ _).mp e,fun t ht => (one t q).mpr (c t ht)⟩
  rintro ⟨⟨q,b⟩,⟨⟨i,hi,m⟩,hb⟩,e,c⟩
  exact ⟨i,hi,q,⟨m,b,hb,(read_spec _ _ _).mpr e⟩,fun t ht => (one t q).mp (c t ht)⟩

def fits (r : Book M K) (n : ℕ) (p : Pos M K n × Code M K n) :=
  let a := (read n p.2).row
  a.m=r.row.m ∧ agree a r.row n ∧ (∀ i < n, r.row.L i ⊆ a.L i) ∧
    r.row.L n ⊆ Lang (M := M) (K := K) (n := n) {p.1}

instance (r : Book M K) (n) (p : Pos M K n × Code M K n) : Decidable (r.fits n p) := by
  let a := read n p.2
  letI : Decidable (∀ i < n, r.row.L i ⊆ a.row.L i) :=
    boundD n _ fun i => subD (r.L i) (a.L i)
  letI : Decidable (r.row.L n ⊆ Lang (M := M) (K := K) (n := n) {p.1}) :=
    subD (r.L n) {p.1}
  unfold fits
  infer_instance

theorem old_iff :
    (∀ F, valid r.row F (k+2+l) → (load r.row F (k+2)).2 ∈ s.row.L (k+1)) ↔
      ∃ p, s.offers (k+1) p ∧ r.fits (k+1) p := by
  constructor
  · intro h
    have m := singleChoice (n := k+2+l) (r := r.row) (V := r.atOne (k+1))
      {p | s.offers (k+1) p} (Set.toFinite _)
      (fun _ _ _ _ e q => ⟨takeLoad q.1 (fun i hi => e i (by omega)),
        fun _ d => q.2 _ (e _ (by omega) d)⟩)
      (fun F d => (one_iff r s F).mp (h F d))
    obtain ⟨p,hp,z⟩ := m
    have u := supports_load (z (fun _ => []) (by simp [valid])).1
    exact ⟨p,hp,u.1,u.2.1,fun i hi t ht =>
      (supports_load (z _ (just_valid ht)).1).2.2 i hi _ (just_mem i t),
      fun t ht => (z _ (just_valid ht)).2 t (just_mem _ _)⟩
  rintro ⟨p,hp,a,b,d,e⟩ F g
  exact (one_iff r s F).mpr ⟨p,hp,⟨F,fun i hi _ m => d i hi (g _ (by omega) _ m),
    load_eq a b (fun _ _ => rfl)⟩,fun _ m => e (g _ (by omega) _ m)⟩

end Book

end Recognizer
end Cyclic
end Covering
