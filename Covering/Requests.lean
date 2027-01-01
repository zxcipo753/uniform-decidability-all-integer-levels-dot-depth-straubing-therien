module

public import Covering.Colors

@[expose] public section
open Set
namespace Covering
variable {M B X : Type}

/-- Simultaneous labellings of one ordered tree. -/
inductive Aligned (p : B → B → B → Prop) : Tree B → Tree B → Tree B → Prop
  | node {a b c : B} (l : List (Tree B × Tree B × Tree B)) (h : p a b c)
      (kids : ∀ t ∈ l, Aligned p t.1 t.2.1 t.2.2) :
      Aligned p (.node a (l.map Prod.fst)) (.node b (l.map fun t => t.2.1))
        (.node c (l.map fun t => t.2.2))

def alignedList (p : B → B → B → Prop) (l u v : List B) :=
  ∃ k : List (B × B × B), k.map Prod.fst = l ∧ k.map (fun t => t.2.1) = u ∧
    k.map (fun t => t.2.2) = v ∧ ∀ t ∈ k, p t.1 t.2.1 t.2.2

theorem choose_pairs {l : List B} {p : B → B → B → Prop}
    (h : ∀ x ∈ l, ∃ y z, p x y z) :
    ∃ k : List (B × B × B), k.map Prod.fst = l ∧ ∀ t ∈ k, p t.1 t.2.1 t.2.2 := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons a l ih =>
    obtain ⟨b,c,hbc⟩ := h a List.mem_cons_self
    obtain ⟨k,hk,hp⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨(a,b,c)::k,by rw [List.map_cons,hk],by rw [List.forall_mem_cons]; exact ⟨hbc,hp⟩⟩

theorem aligned_node {p : B → B → B → Prop} {a b c : B} {l u v : List (Tree B)}
    (h : p a b c) (k : alignedList (Aligned p) l u v) :
    Aligned p (.node a l) (.node b u) (.node c v) := by
  obtain ⟨t,rfl,rfl,rfl,ht⟩ := k
  exact .node t h ht

theorem split_list {p : B → B → B → Prop} {f g : B → Prop} {l : List B}
    (h : ∀ x ∈ l, ∃ y z, p x y z ∧ f y ∧ g z) :
    ∃ u v, alignedList p l u v ∧ (∀ i ∈ u, f i) ∧ ∀ j ∈ v, g j := by
  obtain ⟨k,hk,hp⟩ := choose_pairs (p := fun x y z => p x y z ∧ f y ∧ g z) h
  refine ⟨_,_,⟨k,hk,rfl,rfl,fun t ht => (hp t ht).1⟩,?_,?_⟩
  · intro i hi
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
    exact (hp t ht).2.1
  intro i hi
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hi
  exact (hp t ht).2.2

def contained (S : Set M) : Tree M → Prop
  | .node a l => a ∈ S ∧ ∀ t ∈ l, contained S t

structure Vertex (M : Type) where
  label : M
  level : Fin (H M + 1)
  forest : List (Tree M)

abbrev Request (M : Type) := Tree (Vertex M)

def supports (a : Color M) (r : Vertex M) :=
  r.label = a.label ∧ r.level = a.level ∧
    ∀ t ∈ r.forest, ∃ S ∈ a.upper.val, contained S t

inductive Expands : Template (Color M) → Request M → Prop
  | here {U l v k} {a : Color M} (ha : a ∈ U) (hs : supports a v)
      (h : ∀ t ∈ k, Expands (.node U l) t) : Expands (.node U l) (.node v k)
  | jump {U l t r} (ht : t ∈ l) (h : Expands t r) : Expands (.node U l) r

abbrev Lower (M : Type) := Set (Template (Color M))

def belowRoot (L : Lower M) (t : Request M) := ∃ u ∈ L, Expands u t

def served (a : Color M) (L : Lower M) : Request M → Prop
  | .node v l => supports a v ∧ ∀ t ∈ l, belowRoot L t

def stationed (G : Frame X (Color M)) (s : X) : Request M → Prop
  | .node v l => (∃ a, G.allows s a ∧ supports a v) ∧
      ∀ t ∈ l, ∃ p, G.rel s p ∧ stationed G p t

variable [Monoid M]

def timesLabel (a b c : M) := a=b*c

def timesVertex (a b c : Vertex M) := a.label=b.label*c.label ∧ a.level=b.level ∧
  a.level=c.level ∧ alignedList (Aligned timesLabel) a.forest b.forest c.forest

theorem split_upper {U V : Set M} (t : Tree M) {S : Set M}
    (hsub : S ⊆ setMul U V) (h : contained S t) :
    ∃ u v, Aligned timesLabel t u v ∧ contained U u ∧ contained V v := by
  revert h
  apply Tree.pieces_induction (P := fun r => contained S r →
    ∃ u v, Aligned timesLabel r u v ∧ contained U u ∧ contained V v) t
  intro a l _ ih ht
  rw [contained] at ht
  obtain ⟨b,hb,c,hc,e⟩ := hsub ht.1
  obtain ⟨u,v,hk,hu,hv⟩ := split_list (f := contained U) (g := contained V)
    (p := Aligned timesLabel) (l := l) fun x hx => ih x hx (ht.2 x hx)
  exact ⟨.node b u,.node c v,aligned_node e.symm hk,by rw [contained]; exact ⟨hb,hu⟩,
    by rw [contained]; exact ⟨hc,hv⟩⟩

theorem split_vertex {a b c : Color M} (h : Color.product a b c)
    {x : Vertex M} (hx : supports a x) :
    ∃ y z, timesVertex x y z ∧ supports b y ∧ supports c z := by
  obtain ⟨u,v,hk,hu,hv⟩ := split_list (l := x.forest) (p := Aligned timesLabel)
    (f := fun t => ∃ U ∈ b.upper.val, contained U t)
    (g := fun t => ∃ V ∈ c.upper.val, contained V t) fun t ht => by
      obtain ⟨S,hS,hs⟩ := hx.2.2 t ht
      obtain ⟨_,U,hU,V,hV,hsub⟩ := h.2.2.2 hS
      obtain ⟨i,j,hi,hi',hj'⟩ := split_upper t hsub hs
      exact ⟨i,j,hi,⟨U,hU,hi'⟩,V,hV,hj'⟩
  exact ⟨⟨b.label,b.level,u⟩,⟨c.label,c.level,v⟩,
    ⟨hx.1.trans h.1,hx.2.1.trans h.2.1,hx.2.1.trans h.2.2.1,hk⟩,⟨rfl,rfl,hu⟩,rfl,rfl,hv⟩

theorem split_expansion {t u v : Template (Color M)} {r : Request M}
    (h : Expands t r) (j : Joined Color.product t u v) :
    ∃ y z, Aligned timesVertex r y z ∧ Expands u y ∧ Expands v z := by
  induction h generalizing u v with
  | here ha hs _ ih =>
    cases j with
    | @node A B D l _ labels kids =>
      obtain ⟨b,hb,c,hc,hp⟩ := labels _ ha
      obtain ⟨i,j,hv,hb',hc'⟩ := split_vertex hp hs
      obtain ⟨m,n,hm,hu,hv'⟩ := split_list (p := Aligned timesVertex)
        (f := Expands (.node B (l.map fun t => t.2.1)))
        (g := Expands (.node D (l.map fun t => t.2.2)))
        fun x hx => ih x hx (.node l ⟨_,ha⟩ labels kids)
      exact ⟨_,_,aligned_node hv hm,.here hb hb' hu,.here hc hc' hv'⟩
  | jump ht _ ih =>
    cases j with
    | node l _ _ kids =>
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp ht
      obtain ⟨x,y,hxy,hx,hy⟩ := ih (kids k hk)
      exact ⟨x,y,hxy,.jump (List.mem_map.mpr ⟨k,hk,rfl⟩) hx,
        .jump (List.mem_map.mpr ⟨k,hk,rfl⟩) hy⟩

theorem split_record {a b c : Color M} {L K : Lower M} {r : Request M}
    (hp : Color.product a b c) (h : served a (templateProduct Color.product L K) r) :
    ∃ y z, Aligned timesVertex r y z ∧ served b L y ∧ served c K z := by
  cases r with
  | node v l =>
    rw [served] at h
    obtain ⟨i,j,hv,hi,hj⟩ := split_vertex hp h.1
    obtain ⟨m,n,hm,hl,hk⟩ := split_list (l := l) (p := Aligned timesVertex)
      (f := belowRoot L) (g := belowRoot K) fun x hx => by
        obtain ⟨t,⟨u,hu,v,hv',join⟩,he⟩ := h.2 x hx
        obtain ⟨y,z,hz,hy',hz'⟩ := split_expansion he join
        exact ⟨y,z,hz,⟨u,hu,hy'⟩,v,hv',hz'⟩
    exact ⟨_,_,aligned_node hv hm,by rw [served]; exact ⟨hi,hl⟩,by rw [served]; exact ⟨hj,hk⟩⟩

omit [Monoid M] in
theorem lift_station [Fintype X] (G : Frame X (Color M))
    (anti : ∀ i j, G.rel i j → G.rel j i → i=j)
    {s : X} {r : Request M} (hr : stationed G s r)
    (n : ℕ) (hn : (successors G s).card ≤ n) :
    Expands (decorated G (unroll G n s)) r := by
  revert s n
  apply Tree.pieces_induction (P := fun u => ∀ {s}, stationed G s u → ∀ n,
    (successors G s).card ≤ n → Expands (decorated G (unroll G n s)) u) r
  intro v l _ ih s hs n hn
  rw [stationed] at hs
  obtain ⟨⟨a,ha,hv⟩,hl⟩ := hs
  have child (t) (ht : t ∈ l) : Expands (decorated G (unroll G n s)) t := by
    obtain ⟨p,hp,h⟩ := hl t ht
    by_cases k : G.rel p s
    · have eq := anti s p hp k
      subst p
      exact ih t ht h n hn
    have lt := jump_card G hp k
    cases n with
    | zero => omega
    | succ n =>
      have mem : p ∈ successors G s := by
        classical
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,k⟩
      rw [unroll,decorated]
      apply Expands.jump _ (ih t ht h n (by omega))
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨p,Finset.mem_toList.mpr mem,rfl⟩,rfl⟩
  cases n <;> rw [unroll,decorated] at child ⊢ <;> exact .here ha hv child

def consistent [Fintype X] (G : Frame X (Color M)) (T : Color M → Lower M → Prop) :=
  ∀ s a, G.allows s a → ∃ L, T a L ∧ decorated G (unroll G (Fintype.card X) s) ∈ L

omit [Monoid M] in
theorem table_support [Fintype X] (G : Frame X (Color M))
    (anti : ∀ i j, G.rel i j → G.rel j i → i=j)
    {T : Color M → Lower M → Prop} (hc : consistent G T)
    {s : X} {r : Request M} (hr : stationed G s r) :
    ∃ a L, T a L ∧ served a L r := by
  cases r with
  | node v l =>
    rw [stationed] at hr
    obtain ⟨⟨a,ha,hv⟩,hl⟩ := hr
    obtain ⟨L,hL,hu⟩ := hc s a ha
    refine ⟨a,L,hL,?_⟩
    rw [served]
    refine ⟨hv,?_⟩
    intro t ht
    obtain ⟨p,hp,h⟩ := hl t ht
    refine ⟨_,hu,?_⟩
    by_cases k : G.rel p s
    · have eq := anti s p hp k
      subst p
      exact lift_station G anti h _ (Finset.card_le_univ _)
    have lt := jump_card G hp k
    have card := Finset.card_le_univ (successors G s)
    generalize Fintype.card X = n at card ⊢
    cases n with
    | zero => omega
    | succ n =>
      have mem : p ∈ successors G s := by
        classical
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp,k⟩
      rw [unroll,decorated]
      apply Expands.jump _ (lift_station G anti h n (by omega))
      exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨p,Finset.mem_toList.mpr mem,rfl⟩,rfl⟩

end Covering
