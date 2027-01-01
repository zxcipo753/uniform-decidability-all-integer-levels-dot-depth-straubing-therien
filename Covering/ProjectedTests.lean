module

public import Covering.ProjectedProduct

@[expose] public section
open Set
namespace Covering
namespace Presentation
namespace Projected
open Operation
noncomputable section

variable {X M D : Type} {r : X → X → Prop} [Preorder D]
  (π : Full M X r → D) (K : ℕ)

def occurs (P : Forest M X r) (c : Full M X r) :=
  ∃ t ∈ P, ∃ u ∈ t.pieces, ∃ a ∈ u.root.val, c ∈ a.val

theorem occur_finite (P : Forest M X r) : {c | occurs P c}.Finite := by
  have e : {c | occurs P c} = ⋃ t ∈ P, ⋃ u ∈ t.pieces, ⋃ a ∈ u.root.val, (a.val : Set _) := by
    ext
    simp [occurs]
  rw [e]
  exact P.finite_toSet.biUnion fun t _ => (Tree.pieces_finite t).biUnion fun u _ =>
    u.root.val.finite_toSet.biUnion fun a _ => a.val.finite_toSet

theorem observe_mono (mono : ∀ a b, below a b → π a ≤ π b)
    {P Q : Forest M X r} (le : language permits P ⊆ language permits Q) :
    observe π K P ⊆ observe π K Q := by
  rintro t ⟨sz,u,hu,e⟩
  obtain ⟨v,hv,k⟩ := (inclusion P Q).mp le u hu
  refine ⟨sz,v,hv,Weak.compose (p := meets π) ?_ e k⟩
  rintro s a b ⟨ne,h⟩ d
  refine ⟨ne,?_⟩
  intro z hz
  obtain ⟨nz,g,hg,m⟩ := h _ hz
  obtain ⟨w,hw,f⟩ := d g hg
  refine ⟨nz,w,hw,?_⟩
  intro i hi
  obtain ⟨j,hj,q⟩ := m i hi
  obtain ⟨l,hl,p⟩ := f j hj
  exact ⟨l,hl,q.trans (mono _ _ p)⟩

theorem observe_reflect {P Q : Forest M X r}
    (bound : ∀ t ∈ P, vertices t ≤ K)
    (reflect : ∀ c, occurs P c → ∀ d, π c ≤ π d → below c d)
    (h : observe π K P ⊆ observe π K Q) : language permits P ⊆ language permits Q := by
  apply (inclusion P Q).mpr
  intro t ht
  let f := alternativesOf π
  have w : Weak (meets π) (Codes.liftTree f t) t := by
    apply Tree.pieces_induction (P := fun u => Weak (meets π) (Codes.liftTree f u) u) t
    intro a l _ ih
    rw [Codes.liftTree]
    refine .hit (self_meets π a) ?_
    intro v hv
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hv
    exact .skip hs (ih _ hs)
  obtain ⟨_,u,hu,g⟩ := h (a := Codes.liftTree f t)
    ⟨by rw [Codes.tree_size]; exact bound t ht,t,ht,w⟩
  refine ⟨u,hu,?_⟩
  have mapped : Weak (fun a b => f a=b ∧ ∀ i ∈ a.val, ∀ c ∈ i.val, occurs P c)
      t (Codes.liftTree f t) := by
    apply Tree.pieces_induction (P := fun u => Weak (fun a b => f a=b ∧ ∀ i ∈ a.val,
      ∀ c ∈ i.val, occurs P c) u (Codes.liftTree f u)) t
    intro a l piece ih
    rw [Codes.liftTree]
    refine .hit ⟨rfl,fun i hi _ hc => ⟨t,ht,_,piece,i,hi,hc⟩⟩ ?_
    exact fun v hv => .skip (List.mem_map.mpr ⟨_,hv,rfl⟩) (ih v hv)
  refine Weak.compose (p := lift (lift below)) ?_ mapped g
  rintro a _ b ⟨rfl,k⟩ m i hi
  have own : π '' i.val ∈ f a := by
    refine ⟨(Finset.coe_nonempty.mpr i.property).image _,i,hi,?_⟩
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,hj,le_rfl⟩
  obtain ⟨_,j,hj,z⟩ := m.2 _ own
  refine ⟨j,hj,?_⟩
  intro c hc
  obtain ⟨d,hd,e⟩ := z _ ⟨c,hc,rfl⟩
  exact ⟨d,hd,reflect c (k _ hi _ hc) d e⟩

abbrev Tests (D : Type) (K : ℕ) := {t : Template (Set D) // vertices t ≤ K}

instance [Finite D] : Finite (Tests D K) := (finite_trees K).to_subtype

def scan (P : Forest M X r) : Set (Tests D K) := {t | t.val ∈ observe π K P}

theorem scan_le (P Q : Forest M X r) :
    scan π K P ≤ scan π K Q ↔ observe π K P ⊆ observe π K Q :=
  ⟨fun h t ht => h (a := ⟨t,ht.1⟩) ht,fun h _ ht => h ht⟩

end
/-- A computable bound counting ordered trees directly. -/
def count (d K : ℕ) := (Codes.trees (Fin (2^(2^d))) K).card

noncomputable section
variable (K : ℕ)
theorem tests_bound (D : Type) [Finite D] (d : ℕ) (h : Nat.card D ≤ d) :
    Nat.card (Tests D K) ≤ count d K := by
  classical
  let : Fintype D := Fintype.ofFinite _
  let X := Set (Set D)
  have size : Fintype.card X ≤ 2^(2^d) := by
    unfold X
    rw [Fintype.card_set,Fintype.card_set]
    rw [Nat.card_eq_fintype_card] at h
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) h)
  let f : X → Fin (2^(2^d)) := fun a => Fin.castLE size (Fintype.equivFin X a)
  have inj : Function.Injective f := fun _ _ e =>
    (Fintype.equivFin X).injective (Fin.ext (congrArg (@Fin.val (2^(2^d))) e))
  let g (t : Tests D K) : ↥(Codes.trees (Fin (2^(2^d))) K) :=
    ⟨Codes.liftTree f t.val,(Codes.tree_mem _ _).mpr (by rw [Codes.tree_size]; exact t.property)⟩
  have l : Function.Injective g := by
    intro a b e
    exact Subtype.ext ((Codes.undo (Function.leftInverse_invFun inj)).injective
      (congrArg Subtype.val e))
  simpa only [Nat.card_eq_fintype_card,Fintype.card_coe,count] using Nat.card_le_card_of_injective g l

theorem subsets_bound (D : Type) [Finite D] (d : ℕ) (h : Nat.card D ≤ d) :
    Nat.card (Set (Tests D K)) ≤ 2^count d K := by
  classical
  let : Fintype (Tests D K) := Fintype.ofFinite _
  have e := tests_bound K D d h
  rw [Nat.card_eq_fintype_card] at e
  rw [Nat.card_eq_fintype_card,Fintype.card_set]
  exact Nat.pow_le_pow_right (by decide) e

end
end Projected
end Presentation
end Covering
