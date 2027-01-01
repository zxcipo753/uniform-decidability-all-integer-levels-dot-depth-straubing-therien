module

public import Covering.CyclicScan

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
namespace Recognizer
variable {M : Type} [Fintype M] [DecidableEq M] [Monoid M] {n K : ℕ}
set_option synthInstance.maxSize 12288
set_option maxHeartbeats 900000


variable (S : Finset M) (h : 1 ≤ K)

theorem lone {X : Type} (x : X) : vertices (.node x []) = 1 := by rw [vertices_node]; rfl

def goalPlan (S : Finset M) (h : 1 ≤ K) : Plan M K 0 :=
  {⟨Tree.node (show Finset (Code M K 0) from S) [],(Codes.tree_mem _ _).mpr (le_trans (lone _).le h)⟩}

omit [Monoid M] in
theorem goal_spec (t : Tree M) :
    (show Br M 0 from t) ∈ Lang (goalPlan S h) ↔ everywhere (fun m => m ∈ S) t := by
  let D := layer M K 0
  let a : D.Pos K := ⟨.node S [],(Codes.tree_mem _ _).mpr (le_trans (lone _).le h)⟩
  let rel (m : M) (u : Finset M) := ∃ b ∈ u, b ∈ ({m} : Finset M)
  change (∃ i ∈ ({a} : D.Mask K), i ∈ (D.machine K).start D.read t) ↔ _
  refine (show (∃ i ∈ ({a} : D.Mask K), i ∈ (D.machine K).start D.read t) ↔
      a ∈ (D.machine K).start D.read t by simp).trans ?_
  refine (template_start K D.read t a).trans ?_
  change Weak rel t (.node S []) ↔ _
  induction t using Tree.pieces_induction with
  | _ x l _ ih =>
    rw [everywhere_node]
    constructor
    · intro g
      cases g with
      | skip m _ => cases m
      | hit m c => exact ⟨by simpa [rel] using m,fun b hb => (ih b hb).mp (c b hb)⟩
    exact fun ⟨m,c⟩ => .hit ⟨x,m,Finset.mem_singleton_self x⟩
      fun u hu => (ih _ hu).mpr (c u hu)

def target (T : List (Book M K)) (S : Finset M) (h : 1 ≤ K) :=
  ∃ a ∈ T, Lang (goalPlan S h) ⊆ a.row.L 0

instance (T : List (Book M K)) (h : 1 ≤ K) : Decidable (target T S h) :=
  existsD T _ fun a => subD (goalPlan S h) (a.L 0)

omit [Monoid M] in
theorem target_sound {T : List (Book M K)} (g : target T S h) : paths (rows T) S := by
  obtain ⟨a,ha,u⟩ := g
  refine ⟨a.row,List.mem_map_of_mem ha,?_⟩
  intro x hx l hl
  apply u
  apply (goal_spec S h _).mpr
  induction l generalizing x with
  | nil => rw [Grid.path,everywhere_node]; exact ⟨hx,by simp⟩
  | cons y l ih =>
    rw [Grid.path,everywhere_node]
    rw [List.forall_mem_cons] at hl
    exact ⟨hx,by simpa using ih y hl.1 hl.2⟩

theorem target_complete {w c : Sizes} {l} (a : C M w c (1+l))
    (m : cross (prefixRow M w c l a).data.2 S) {T : List (Book M K)}
    (z : row w c (1+l) a ∈ rows T) : target T S h := by
  obtain ⟨v,hv,e⟩ := List.mem_map.mp z
  refine ⟨v,hv,?_⟩
  rw [e,first_language]
  obtain ⟨u,hu,b⟩ := m
  intro t ht
  refine ⟨u,hu,?_⟩
  have d := (goal_spec S h t).mp ht
  clear ht
  obtain ⟨x,g⟩ := u
  have aux (u : Tree M) (a : everywhere (fun m => m ∈ S) u) :
      Weak (choiceAt (serves (M := M) w c 0)) u (.node x g) := by
    induction u using Tree.pieces_induction with
    | _ y f _ ih =>
      rw [everywhere_node] at a
      exact .hit (b y a.1) fun q hq => ih _ hq (a.2 q hq)
  exact aux _ d

end Recognizer
end Cyclic
end Covering
