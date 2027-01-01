module

public import Covering.CyclicBound

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {A M : Type} [Monoid M] [Finite M] {w c : Sizes} {l : ℕ}

abbrev Head (M : Type) [Monoid M] [Finite M] (w c : Sizes) := D (sorts M w c 0) (w 0)

def cross (E : Head M w c) (S : Set M) :=
  ∃ u ∈ E.val, ∀ x ∈ S, choiceAt (serves w c 0) x u.root

theorem single {X : Type} (u : Tree X) (h : vertices u ≤ 1) : u = .node u.root [] := by
  obtain ⟨a,_|⟨⟨b,l⟩,k⟩⟩ := u
  · rfl
  simp only [vertices_node,List.map_cons,List.sum_cons] at h
  omega

theorem path_choices {p : M → Set (C M w c 0) → Prop} {V : Set (C M w c 0)}
    (x : M) (s : List M) :
    Weak p (Grid.path x s) (.node V []) ↔ ∀ i ∈ x::s, p i V := by
  induction s generalizing x with
  | nil =>
    rw [Grid.path]
    constructor
    · intro h
      cases h with
      | hit m _ => simpa using m
      | skip m _ => cases m
    exact fun g => .hit (g x List.mem_cons_self) (by simp)
  | cons y s ih =>
    rw [Grid.path,List.forall_mem_cons,← ih]
    constructor
    · intro h
      cases h with
      | hit m k => exact ⟨m,k _ List.mem_cons_self⟩
      | skip m _ => cases m
    exact fun ⟨m,k⟩ => .hit m (by simpa)

theorem cross_iff (one : w 0=1) (E : Head M w c) (S : Set M) (ne : S.Nonempty) :
    cross E S ↔ ∀ i ∈ S, ∀ s : List M, (∀ z ∈ s, z ∈ S) → Grid.path i s ∈ lang w c 0 E := by
  classical
  constructor
  · rintro ⟨u,hu,h⟩ i hi s hs
    refine ⟨u,hu,?_⟩
    have e := single u ((E.property.1 _ hu).1.trans_eq one)
    erw [e,path_choices (M := M) (w := w) (c := c)]
    exact List.forall_mem_cons.mpr ⟨h _ hi,fun j hj => h _ (hs j hj)⟩
  intro k
  obtain ⟨x,hx⟩ := ne
  let f := (Set.toFinite S).toFinset
  obtain ⟨u,hu,h⟩ := k x hx f.toList (by simp [f])
  refine ⟨u,hu,?_⟩
  have e := single u ((E.property.1 _ hu).1.trans_eq one)
  erw [e,path_choices (M := M) (w := w) (c := c)] at h
  intro i hi
  exact h i (List.mem_cons_of_mem _ (by simpa [f]))

variable [Finite A] (I : Input A M) (b : Basis)

def candidate (w c : Sizes) (l : ℕ) (S : Set M) :=
  ∃ T : List (Row M), T.Nodup ∧ T.length ≤ Nat.card (C M w c (1+l)) ∧
    finiteList I b w c (1+l) T ∧
    ∃ a : C M w c (1+l), row w c (1+l) a ∈ T ∧ cross (prefixRow M w c l a).data.2 S

theorem candidate_spec (l : ℕ) (S : Set M) (ne : S.Nonempty) :
    Pointlike (positive b A l).compare I.μ S ↔ ∃ w c, w 0=1 ∧ candidate I b w c l S := by
  constructor
  · intro h
    obtain ⟨w,c,one,pos,ok,pass⟩ := one_grid I b l
    rw [Nat.add_comm l 1] at pos ok pass
    obtain ⟨T,k,inc⟩ := order_rows I b (n := 1+l) ⟨ok,pass⟩
    obtain ⟨x,d,hd,g⟩ := semantic_complete I b w c l ok (pos 0 (by omega)) S h
    obtain ⟨U,nd,len,f,r,m,v⟩ := shorten (show finiteList I b w c (1+l) T from k T inc) S
      ⟨_,inc x d hd,by rw [first_language]; exact g⟩
    obtain ⟨p,q,e⟩ := List.append_of_mem m
    obtain ⟨a,rfl⟩ := (f p r q e).1
    rw [first_language] at v
    exact ⟨w,c,one,U,nd,len,f,a,m,(cross_iff one _ S ne).mpr v⟩
  rintro ⟨w,c,one,T,_,_,f,a,m,g⟩
  have k : paths T S := ⟨_,m,by rw [first_language]; exact (cross_iff one _ S ne).mp g⟩
  rw [Nat.add_comm 1 l] at f
  exact (finite_iff I b l S).mpr ⟨w,c,T,f,k⟩

end
end Cyclic
end Covering
