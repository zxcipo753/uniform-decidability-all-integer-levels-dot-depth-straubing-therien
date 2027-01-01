module

public import Covering.GridPersistence

@[expose] public section
open Set
namespace Covering
namespace Grid

variable {X Y M : Type}

theorem all_mono {p q : X → Prop} (h : ∀ i, p i → q i) {t} (m : everywhere p t) :
    everywhere q t := by
  revert m
  apply Tree.pieces_induction (P := fun u => everywhere p u → everywhere q u) t
  intro a l _ ih m
  rw [everywhere_node] at m ⊢
  exact ⟨h _ m.1,fun v hv => ih v hv (m.2 v hv)⟩

theorem all_quant {p : Y → X → Prop} (t : Tree X) :
    (∀ i, everywhere (p i) t) ↔ everywhere (fun x => ∀ i, p i x) t := by
  apply Tree.pieces_induction (P := fun u => (∀ i, everywhere (p i) u) ↔
    everywhere (fun x => ∀ i, p i x) u) t
  intro a l _ ih
  simp only [everywhere_node]
  exact ⟨fun h => ⟨fun i => (h i).1,fun v hv => (ih v hv).mp fun i => (h i).2 v hv⟩,
    fun h i => ⟨h.1 i,fun v hv => (ih v hv).mpr (h.2 v hv) i⟩⟩

/-- Both projections of the list of pairs have their original order and multiplicity. -/
inductive Sync (p : X → X → Prop) : Tree X → Tree X → Prop
  | node {a b} (m : p a b) (l : List (Tree X × Tree X))
      (kids : ∀ i ∈ l, Sync p i.1 i.2) :
      Sync p (.node a (l.map Prod.fst)) (.node b (l.map Prod.snd))

theorem sync_refl {p : X → X → Prop} (h : ∀ x, p x x) (t) : Sync p t t := by
  apply Tree.pieces_induction (P := fun u => Sync p u u) t
  intro a l _ ih
  let q := l.map fun x => (x,x)
  have k : ∀ i ∈ q, Sync p i.1 i.2 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ih j hj
  simpa [q,Function.comp_def] using Sync.node (h a) q k

theorem sync_mono {p q : X → X → Prop} (h : ∀ a b, p a b → q a b)
    {t u} (e : Sync p t u) : Sync q t u := by
  induction e with
  | node m l _ ih => exact .node (h _ _ m) l ih

theorem sync_eq {p : X → X → Prop} (h : ∀ a b, p a b → a=b)
    {t u} (e : Sync p t u) : t=u := by
  induction e with
  | node m l _ ih => exact congrArg₂ Tree.node (h _ _ m) (List.map_congr_left ih)

theorem select_children (l : List X) (p : Y → X → Prop)
    (h : ∀ x ∈ l, ∃ y, p y x) :
    ∃ k : List (Y × X), k.map Prod.snd=l ∧ ∀ z ∈ k, p z.1 z.2 := by
  induction l with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons i l ih =>
    obtain ⟨j,m⟩ := h i List.mem_cons_self
    obtain ⟨k,e,g⟩ := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht))
    exact ⟨(j,i)::k,by rw [List.map_cons,e],List.forall_mem_cons.mpr ⟨m,g⟩⟩

theorem weak_change (p : X → X → Prop) (good limit : X → Prop)
    (r s : X → Y → Prop)
    (h : ∀ x y, good x → r x y → ∃ z, p z x ∧ limit z ∧ s z y)
    {t u} (m : Weak r t u) (k : everywhere good t) :
    ∃ v, Sync p v t ∧ everywhere limit v ∧ Weak s v u := by
  induction m with
  | @hit a b l g e _ ih =>
    rw [everywhere_node] at k
    obtain ⟨z,hz,hk,he⟩ := h a b k.1 e
    obtain ⟨f,rfl,info⟩ := select_children l (fun v t => Sync p v t ∧ everywhere limit v ∧
        Weak s v (.node b g)) fun i hi => ih i hi (k.2 _ hi)
    refine ⟨_,.node hz f (fun i hi => (info i hi).1),?_,.hit he ?_⟩
    · rw [everywhere_node]
      refine ⟨hk,?_⟩
      intro i hi
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      exact (info j hj).2.1
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact (info j hj).2.2
  | skip e _ ih =>
    obtain ⟨v,d,l,w⟩ := ih k
    exact ⟨v,d,l,.skip e w⟩

/-- Index zero is the highest grade. The first t indices must stay fixed. -/
def keep (t : ℕ) : (n : ℕ) → Req M n → Req M n → Prop
  | 0, a, b => a=b
  | n+1, a, b => (n < t → a.1=b.1) ∧ Sync (keep t n) a.2 b.2

/-- The maximum at position i is at most B, over all occurrences. -/
def atMost (i B : ℕ) : (n : ℕ) → Req M n → Prop
  | 0, _ => True
  | n+1, a => (i=n → a.1 ≤ B) ∧ everywhere (atMost i B n) a.2

def limited (t B n : ℕ) (a : Req M n) := ∀ i : Fin t, atMost i.val B n a

/-- A strict drop is witnessed by a separating integer between two maxima
at the first changed position. Every earlier position is kept pointwise. -/
def safe : (n : ℕ) → Req M n → Req M n → Prop
  | 0, a, b => a=b
  | n+1, a, b => Sync (safe n) a.2 b.2 ∧
      ((a.2=b.2 ∧ a.1 ≤ b.1) ∨
        ∃ i < n, ∃ B, Sync (keep i n) a.2 b.2 ∧ everywhere (atMost i B n) a.2 ∧
          ¬ everywhere (atMost i B n) b.2)

def move (t n : ℕ) (a b : Req M n) := safe n a b ∧ keep t n a b

theorem keep_self (t n) (r : Req M n) : keep t n r r := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨fun _ => rfl,sync_refl ih _⟩

theorem safe_self (n) (r : Req M n) : safe n r r := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨sync_refl ih _,.inl ⟨rfl,le_rfl⟩⟩

theorem keep_all {t n} (h : n ≤ t) (a b : Req M n) (k : keep t n a b) : a=b := by
  induction n with
  | zero => exact k
  | succ n ih =>
    rw [keep] at k
    exact Prod.ext (k.1 h) (sync_eq (ih (by omega)) k.2)

theorem less_fixed {t u n} (le : t ≤ u) (a b : Req M n) (k : keep u n a b) : keep t n a b := by
  induction n with
  | zero => exact k
  | succ n ih =>
    rw [keep] at k ⊢
    exact ⟨fun m => k.1 (lt_of_lt_of_le m le),sync_mono ih k.2⟩

theorem bound_raise {B C} (le : B ≤ C) (n i) (a : Req M n) (h : atMost i B n a) :
    atMost i C n a := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [atMost] at h ⊢
    exact ⟨fun e => (h.1 e).trans le,all_mono ih h.2⟩

abbrev cap (B : ℕ) : Sizes := fun _ => B

theorem full_raise {B C} (le : B ≤ C) (n) (a : Req M n) (h : within (cap B) n a) :
    within (cap C) n a := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [within] at h ⊢
    exact ⟨h.1.trans le,all_mono ih h.2⟩

theorem full_at {B} (i n) (a : Req M n) (h : within (cap B) n a) :
    atMost i B n a := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [within] at h
    exact ⟨fun _ => h.1,all_mono ih h.2⟩

theorem limited_full {B t n} (le : n ≤ t) (a : Req M n) (h : limited t B n a) :
    within (cap B) n a := by
  induction n with
  | zero => trivial
  | succ n ih =>
    have k := h ⟨n,le⟩
    rw [atMost] at k
    refine ⟨k.1 rfl,all_mono (ih (by omega)) ?_⟩
    exact (all_quant (p := fun i : Fin t => atMost i.val B n) _).mp (fun i => (h i).2)

end Grid
end Covering
