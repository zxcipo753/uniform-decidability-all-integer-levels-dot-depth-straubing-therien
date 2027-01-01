module

public import Covering.Rank

@[expose] public section
open Set
namespace Covering
variable {D : Type} [Monoid D]

def principal (x : D) : Set D := {y | ∃ a b, a*x*b = y}

def chains (I : Set D) : Set (Set (Set D)) :=
  {c | c ⊆ principal '' I ∧ IsChain (· ⊆ ·) c}

variable [Finite D]

theorem longest_exists (I : Set D) :
    ∃ c ∈ chains I, ∀ t ∈ chains I, t.ncard ≤ c.ncard := by
  obtain ⟨c,hc,hm⟩ := Set.Finite.exists_maximalFor Set.ncard (chains I) (toFinite _)
    ⟨∅,empty_subset _,by simp [IsChain]⟩
  exact ⟨c,hc,fun t ht => le_of_not_gt fun k => k.not_ge (hm ht k.le)⟩

noncomputable def heightJ (I : Set D) := (longest_exists I).choose.ncard
noncomputable def depthJ (x : D) := heightJ (principal x)

theorem heightJ_card (I : Set D) : heightJ I ≤ Nat.card D :=
  (ncard_le_ncard (longest_exists I).choose_spec.1.1).trans
    ((ncard_image_le (toFinite I)).trans (ncard_le_card I))

theorem heightJ_mono {I J : Set D} (h : I ⊆ J) : heightJ I ≤ heightJ J :=
  (longest_exists J).choose_spec.2 _ ⟨(longest_exists I).choose_spec.1.1.trans (image_mono h),
    (longest_exists I).choose_spec.1.2⟩

omit [Finite D] in
theorem principal_self (x : D) : x ∈ principal x := ⟨1,1,by simp⟩

omit [Finite D] in
theorem principal_mono {x y : D} (h : x ∈ principal y) : principal x ⊆ principal y := by
  obtain ⟨a,b,rfl⟩ := h
  rintro _ ⟨u,v,rfl⟩
  exact ⟨u*a,b*v,by simp only [mul_assoc]⟩

theorem depthJ_pos (x : D) : 0 < depthJ x := by
  have h : {principal x} ∈ chains (principal x) :=
    ⟨singleton_subset_iff.mpr ⟨x,principal_self x,rfl⟩,by simp [IsChain]⟩
  simpa [depthJ,heightJ,Nat.lt_iff_add_one_le] using (longest_exists (principal x)).choose_spec.2 _ h

theorem depthJ_left (x y : D) : depthJ (x*y) ≤ depthJ x :=
  heightJ_mono (principal_mono ⟨1,y,by simp⟩)

theorem depthJ_right (x y : D) : depthJ (x*y) ≤ depthJ y :=
  heightJ_mono (principal_mono ⟨x,1,by simp⟩)

theorem depthJ_strict {x y : D} (h : x ∈ principal y) (k : rank x < rank y) :
    depthJ x < depthJ y := by
  let c := (longest_exists (principal x)).choose
  have hc : c ∈ chains (principal x) := (longest_exists _).choose_spec.1
  have back : y ∉ principal x := by
    rintro ⟨u,v,e⟩
    exact k.not_ge (e ▸ (rank_left (u*x) v).trans (rank_right u x))
  have sub (z) (hz : z ∈ c) : z ⊆ principal x := by
    obtain ⟨a,ha,rfl⟩ := hc.1 hz
    exact principal_mono ha
  have hn : principal y ∉ c := fun m => back (sub _ m (principal_self _))
  have hnew : insert (principal y) c ∈ chains (principal y) :=
    ⟨insert_subset ⟨y,principal_self y,rfl⟩ (hc.1.trans (image_mono (principal_mono h))),
      hc.2.insert fun z hz _ => Or.inr ((sub z hz).trans (principal_mono h))⟩
  have d := (longest_exists _).choose_spec.2 _ hnew
  rw [ncard_insert_of_notMem hn] at d
  exact d

theorem correction_drop [PartialOrder D]
    (mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
    {e p : D} (idem : e*e=e) (le : e ≤ p) (escape : ¬e*p*e ≤ e) :
    depthJ (e*p*e) < depthJ e :=
  depthJ_strict ⟨1,p*e,by simp only [one_mul,mul_assoc]⟩ (sandwich_drop mono idem le escape)

end Covering
