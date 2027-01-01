module

public import Covering.CyclicLoad

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {X Y M : Type} {n : ℕ}

def AssocAt (p : X → X → X → Prop) (t : X) :=
  ∀ a b c, (∃ u, p t u c ∧ p u a b) ↔ (∃ v, p t a v ∧ p v b c)

theorem cons_align {p : X → X → X → Prop} {x l u v}
    (h : alignedList p (x::l) u v) :
    ∃ a b s t, u=a::s ∧ v=b::t ∧ p x a b ∧ alignedList p l s t := by
  obtain ⟨_|⟨⟨i,j,k⟩,w⟩,e,rfl,rfl,h⟩ := h
  · contradiction
  obtain ⟨rfl,rfl⟩ := List.cons.inj e
  exact ⟨_,_,_,_,rfl,rfl,h _ List.mem_cons_self,w,rfl,rfl,rfl,
    fun t ht => h t (List.mem_cons_of_mem _ ht)⟩

theorem nil_align {p : X → X → X → Prop} {u v}
    (h : alignedList p [] u v) : u=[] ∧ v=[] := by
  obtain ⟨_|⟨i,w⟩,e,rfl,rfl,_⟩ := h
  · exact ⟨rfl,rfl⟩
  contradiction

theorem push_align {p : X → X → X → Prop} {x a b l u v}
    (h : p x a b) (k : alignedList p l u v) : alignedList p (x::l) (a::u) (b::v) := by
  obtain ⟨w,rfl,rfl,rfl,e⟩ := k
  exact ⟨(x,a,b)::w,rfl,rfl,rfl,List.forall_mem_cons.mpr ⟨h,e⟩⟩

theorem list_assoc {p : X → X → X → Prop} (l : List X) (h : ∀ t ∈ l, AssocAt p t) :
    AssocAt (alignedList p) l := by
  induction l with
  | nil =>
    have e : alignedList p [] [] [] := ⟨[],rfl,rfl,rfl,by simp⟩
    intro a b c
    constructor <;> rintro ⟨u,i,j⟩
    · obtain ⟨rfl,rfl⟩ := nil_align i
      obtain ⟨rfl,rfl⟩ := nil_align j
      exact ⟨_,e,e⟩
    obtain ⟨rfl,rfl⟩ := nil_align i
    obtain ⟨rfl,rfl⟩ := nil_align j
    exact ⟨_,e,e⟩
  | cons x l ih =>
    have m := h x List.mem_cons_self
    have k := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    intro a b c
    constructor <;> rintro ⟨u,i,j⟩
    · obtain ⟨y,z,s,t,rfl,rfl,f,g⟩ := cons_align i
      obtain ⟨v,w,q,r,rfl,rfl,d,e⟩ := cons_align j
      obtain ⟨_,a,b⟩ := (m v w z).mp ⟨_,f,d⟩
      obtain ⟨_,c,d⟩ := (k q r t).mp ⟨_,g,e⟩
      exact ⟨_,push_align a c,push_align b d⟩
    obtain ⟨y,z,s,t,rfl,rfl,f,g⟩ := cons_align i
    obtain ⟨v,w,q,r,rfl,rfl,d,e⟩ := cons_align j
    obtain ⟨_,a,b⟩ := (m y v w).mpr ⟨_,f,d⟩
    obtain ⟨_,c,d⟩ := (k s q r).mpr ⟨_,g,e⟩
    exact ⟨_,push_align a c,push_align b d⟩

theorem tree_assoc {p : X → X → X → Prop} (h : ∀ a, AssocAt p a) (t : Tree X) :
    AssocAt (Aligned p) t := by
  apply Tree.pieces_induction (P := AssocAt (Aligned p)) t
  rintro x l _ ih ⟨a,s⟩ ⟨b,u⟩ ⟨c,v⟩
  constructor <;> rintro ⟨⟨y,w⟩,i,j⟩ <;> rw [Codes.node_iff] at i j
  · obtain ⟨_,d,e⟩ := (h x a b c).mp ⟨_,i.1,j.1⟩
    obtain ⟨_,f,g⟩ := (list_assoc l ih s u v).mp ⟨_,i.2,j.2⟩
    exact ⟨_,aligned_node d f,aligned_node e g⟩
  obtain ⟨_,d,e⟩ := (h x a b c).mpr ⟨_,i.1,j.1⟩
  obtain ⟨_,f,g⟩ := (list_assoc l ih s u v).mpr ⟨_,i.2,j.2⟩
  exact ⟨_,aligned_node d f,aligned_node e g⟩

variable [Monoid M]

def mulR : (n : ℕ) → Req M n → Req M n → Req M n → Prop
  | 0,t,a,b => timesLabel (M := M) t a b
  | n+1,t,a,b => t.1=a.1 ∧ t.1=b.1 ∧ Aligned (mulR n) t.2 a.2 b.2

abbrev mult (n : ℕ) := Aligned (mulR (M := M) n)

theorem mul_assoc_at (n) (t : Req M n) : AssocAt (mulR n) t := by
  induction n with
  | zero =>
    change ∀ a b c : M, (∃ u : M, t=u*c ∧ u=a*b) ↔ (∃ v : M, t=a*v ∧ v=b*c)
    simp [mul_assoc]
  | succ n ih =>
    intro a b c
    simp only [mulR]
    have m := tree_assoc ih t.2 a.2 b.2 c.2
    constructor
    · rintro ⟨u,⟨e,g,p⟩,f,i,q⟩
      obtain ⟨v,h,k⟩ := m.mp ⟨_,p,q⟩
      exact ⟨(t.1,v),⟨e.trans f,rfl,h⟩,e.trans i,g,k⟩
    rintro ⟨u,⟨e,g,p⟩,f,i,q⟩
    obtain ⟨v,h,k⟩ := m.mpr ⟨_,p,q⟩
    exact ⟨(t.1,v),⟨rfl,g.trans i,h⟩,e,g.trans f,k⟩

theorem branch_assoc (n) (t : Br M n) : AssocAt (mult n) t :=
  tree_assoc (mul_assoc_at n) t

theorem peak_eq {Z : Type} [LinearOrder Y] [OrderBot Y] {f : X → Y} {l : List Z}
    {a b : Z → X} (h : ∀ t ∈ l, f (a t) = f (b t)) :
    peak f (l.map a) = peak f (l.map b) :=
  le_antisymm (peak_map fun t m => (h t m).le) (peak_map fun t m => (h t m).ge)

def sameData (n) (t a : Req M n) :=
  rank n t = rank n a ∧ ∀ i, high i n t = high i n a

def sameTree (n) (t a : Br M n) :=
  pathMax (rank n) t = pathMax (rank n) a ∧
  ∀ i, largest (high i n) t = largest (high i n) a

omit [Monoid M] in
theorem same_node {Z : Type} {l : List Z} {a b : Z → Br M n} {s t : Req M n}
    (e : sameData n s t) (k : ∀ i ∈ l, sameTree n (a i) (b i)) :
    sameTree n (.node s (l.map a)) (.node t (l.map b)) := by
  constructor
  · rw [pathMax_node,pathMax_node,peak_id,peak_id,e.1,peak_eq (a := a) (b := b) (fun i h => (k i h).1)]
  intro i
  rw [largest_node,largest_node,peak_id,peak_id,e.2,peak_eq (a := a) (b := b) (fun j h => (k j h).2 i)]

theorem aligned_same (h : ∀ t a b : Req M n, mulR n t a b → sameData n t a ∧ sameData n t b)
    {t a b : Br M n} (e : mult n t a b) : sameTree n t a ∧ sameTree n t b := by
  induction e with
  | node l m _ ih =>
    exact ⟨same_node (h _ _ _ m).1 (fun i k => (ih i k).1),
      same_node (h _ _ _ m).2 (fun i k => (ih i k).2)⟩

omit [Monoid M] in
theorem same_req {t a : Req M (n+1)} (e : t.1 = a.1) (k : sameTree n t.2 a.2) :
    sameData (n+1) t a := by
  constructor
  · rw [rank,rank,e,k.1]
    simp only [k.2]
    rfl
  intro i
  rw [high_succ,high_succ,e,k.2]

theorem product_same (n) (t a b : Req M n) (h : mulR n t a b) :
    sameData n t a ∧ sameData n t b := by
  induction n with
  | zero => exact ⟨⟨rfl,fun _ => rfl⟩,rfl,fun _ => rfl⟩
  | succ n ih =>
    rw [mulR] at h
    have m := aligned_same ih h.2.2
    exact ⟨same_req h.1 m.1,same_req h.2.1 m.2⟩

theorem split_small {F : Forests M} {t a b : Br M n} (h : small F n t) (e : mult n t a b) :
    small F n a ∧ small F n b := by
  have f {u} (m : sameTree n t u) : small F n u :=
    ⟨m.1 ▸ h.1,fun i => m.2 i ▸ h.2 i⟩
  obtain ⟨i,j⟩ := aligned_same (product_same n) e
  exact ⟨f i,f j⟩

end
end Cyclic
end Covering
