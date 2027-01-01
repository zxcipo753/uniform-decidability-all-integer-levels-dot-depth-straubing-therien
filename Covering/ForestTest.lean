module

public import Covering.WeakOrder

@[expose] public section
open Set
namespace Covering
namespace Presentation

variable {A B : Type}
def language (r : A → B → Prop) (P : Finset (Tree B)) :=
  {t | ∃ u ∈ P, Weak r t u}

def mapsTo (s : B → B → Prop) (P Q : Finset (Tree B)) :=
  ∀ t ∈ P, ∃ u ∈ Q, Weak s t u

def sim (r : A → B → Prop) (t u : Tree B) :=
  ∀ w, Weak r w t → Weak r w u

variable (r : A → B → Prop)

/-- A finite collection of failures can be tested together below one new root. -/
theorem simultaneous (t : Tree B) (Q : Finset (Tree B)) (no : ∀ u ∈ Q, ¬sim r t u)
    (a : A) (h : r a t.root) :
    ∃ l, Weak r (.node a l) t ∧ ∀ u ∈ Q, ¬ Weak r (.node a l) u := by
  classical
  choose f hf using fun u : Q => not_forall.mp (no u.val u.property)
  let l := Q.attach.toList.map f
  refine ⟨l,?_,?_⟩
  · cases t
    apply Weak.hit h
    intro i hi
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
    exact (not_imp.mp (hf u)).1
  intro u hu w
  let i : Q := ⟨u,hu⟩
  have below : Weak (@Eq A) (f i) (.node a l) :=
    .skip (List.mem_map.mpr ⟨i,Finset.mem_toList.mpr (Finset.mem_attach _ _),rfl⟩)
      (Weak.refl (fun _ => rfl) _)
  exact (not_imp.mp (hf i)).2 (Weak.compose (r := Eq) (s := r) (p := r)
    (fun e k => e.symm ▸ k) below w)

variable {s : B → B → Prop} (label : ∀ b c, s b c ↔ ∀ a, r a b → r a c)

include label in
theorem sim_map (t u : Tree B) (h : sim r t u) : Weak s t u := by
  classical
  revert u
  apply Tree.pieces_induction (P := fun t => ∀ u, sim r t u → Weak s t u) t
  intro b l _ ih u
  apply Tree.pieces_induction (P := fun v => sim r (.node b l) v → Weak s (.node b l) v) u
  intro c k _ sub inc
  by_cases next : ∃ v ∈ k, sim r (.node b l) v
  · obtain ⟨v,hv,m⟩ := next
    exact .skip hv (sub v hv m)
  apply Weak.hit
  · apply (label _ _).mpr
    intro a ha
    obtain ⟨f,hf,no⟩ := simultaneous r (.node b l) k.toFinset
      (fun v hv h => next ⟨v,List.mem_toFinset.mp hv,h⟩) a ha
    cases inc _ hf with
    | hit e _ => exact e
    | skip m below => exact False.elim (no _ (List.mem_toFinset.mpr m) below)
  exact fun t ht => ih _ ht _ fun w hw => inc _ (.skip ht hw)

include label in
theorem language_iff (occurs : ∀ b, ∃ a, r a b) (P Q : Finset (Tree B)) :
    language r P ⊆ language r Q ↔ mapsTo s P Q := by
  classical
  constructor
  · intro h t ht
    by_contra no
    have none : ∀ u ∈ Q, ¬sim r t u := fun u hu k => no ⟨u,hu,sim_map r label t u k⟩
    obtain ⟨a,ha⟩ := occurs t.root
    obtain ⟨l,m,n⟩ := simultaneous r t Q none a ha
    obtain ⟨u,hu,hu'⟩ := h (show Tree.node a l ∈ language r P from ⟨_,ht,m⟩)
    exact n u hu hu'
  rintro w _ ⟨v,hv,m⟩
  obtain ⟨u,hu,g⟩ := w _ hv
  exact ⟨u,hu,Weak.compose (r := r) (s := s) (p := r)
    (fun a b => (label _ _).mp b _ a) m g⟩

end Presentation
end Covering
