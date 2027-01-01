module

public import Covering.GridChoice
public import Covering.AllPowers

@[expose] public section
open Set
namespace Covering
namespace Grid
open Classes Free Representatives

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis)

def wordsFor {X : Type} (j : ℕ) (h : Word A → X → Prop) :=
  (positive b A j).compare.frame h

def realizes : (n j : ℕ) → Word A → Req M n → Prop
  | 0, _, x, r => I.μ x=r
  | n+1, j, x, r => realizes n (j+1) x r.2.root ∧
      ∀ t ∈ r.2.kids, (wordsFor b j (realizes n (j+1))).above x t

variable (n j : ℕ) (w c : Sizes)

theorem realize_tree
    (ih : ∀ y r, supported I b w c n (j+1) y r → realizes I b n (j+1) y r)
    {t u} (m : Weak (atVertex I b w c n j) t u)
    (x) (h : (original _).above (point (positive b A j) x) u) :
    (wordsFor b j (realizes I b n (j+1))).above x t := by
  induction m generalizing x with
  | @hit a d l s e _ ind =>
    rw [Frame.above] at h ⊢
    obtain ⟨y,hx,k,hs⟩ := h
    obtain rfl : y=d := k
    obtain ⟨z,rfl,sup⟩ := e
    exact ⟨z,(order _ _ _).mp hx,ih z a sup,fun v hv => ind v hv z (by
      rw [Frame.above]; exact ⟨_,le_rfl,rfl,hs⟩)⟩
  | skip e _ ind =>
    rw [Frame.above] at h
    obtain ⟨z,m,_,k⟩ := h
    exact ind x ((original _).down m (k _ e))

theorem true_realization (ok : sufficient M w c n) (x r) (h : supported I b w c n j x r) :
    realizes I b n j x r := by
  induction n generalizing j x with
  | zero =>
    obtain ⟨a,k,e⟩ := h
    exact Eq.trans ((start_graph I x _).mp k) e
  | succ n ih =>
    obtain ⟨a,k,e⟩ := h
    rw [realizes]
    rw [serves] at e
    have p := (eval I b w c n (j+1)).project_step _ (all_laws b j)
      a.tag.1 a.tag.2 x a.data.1 a.data.2 k
    have prev := previous_grid ok
    refine ⟨ih (j+1) prev x _ ⟨_,p.1,e.2.1⟩,?_⟩
    intro t ht
    obtain ⟨u,_,g,z⟩ := (branch_classes I b w c n j prev x t).mp
      (allowed_mono p.2 (e.2.2 _ ht))
    exact realize_tree I b n j w c (ih (j+1) prev) z x g

def prefixRow (M : Type) [Monoid M] [Finite M] (w c : Sizes) :
    (l : ℕ) → Col (sorts M w c (1+l)) → Col (sorts M w c 1)
  | 0, a => a
  | l+1, a => prefixRow M w c l ⟨a.tag.1,a.data.1⟩

theorem prefix_true (l j) (x a) (h : (eval I b w c (1+l) j).holds x a) :
    (eval I b w c 1 (j+l)).holds x (prefixRow M w c l a) := by
  induction l generalizing j with
  | zero => exact h
  | succ l ih =>
    have e := (eval I b w c (1+l) (j+1)).project_step _ (all_laws b j)
      a.tag.1 a.tag.2 x a.data.1 a.data.2 h
    rw [show j+(l+1)=j+1+l by omega]
    exact ih (j+1) _ e.1

theorem prefix_extend (l j) (x) (a : Col (sorts M w c 1)) :
    prefixRow M w c l (extend I b 1 w c x a l j) = a := by
  induction l generalizing j with
  | zero => rfl
  | succ l ih => exact ih (j+1)

def path (x : M) : List M → Tree M
  | [] => .node x []
  | y::l => .node x [path y l]

def query (l : ℕ) (a : Col (sorts M w c (1+l))) (S : Set M) :=
  ∀ i ∈ S, ∀ s : List M, (∀ z ∈ s, z ∈ S) →
    allowed (serves w c 0) (prefixRow M w c l a).data.2 (path i s)

theorem path_spells (x) (i : M) (s : List M)
    (h : (wordsFor b j (realizes I b 0 (j+1))).above x (path i s)) :
    (positive b A j).compare.spells I.μ x (i::s) := by
  induction s generalizing i x with
  | nil =>
    erw [path,Frame.above] at h
    obtain ⟨y,g,k,_⟩ := h
    exact ⟨y,g,k,trivial⟩
  | cons z s ih =>
    erw [path,Frame.above] at h
    obtain ⟨y,g,k,d⟩ := h
    exact ⟨y,g,k,ih y z (d _ List.mem_cons_self)⟩

theorem semantic_sound (l : ℕ) (S : Set M) (x a) (h : (eval I b w c (1+l) 0).holds x a)
    (q : query w c l a S) : Pointlike (positive b A l).compare I.μ S := by
  have g := prefix_true I b w c l 0 x a h
  rw [Nat.zero_add] at g
  let d := prefixRow M w c l a
  have incl := ((eval I b w c 0 (l+1)).project_step _ (all_laws b l)
    d.tag.1 d.tag.2 x d.data.1 d.data.2 g).2
  have ok : sufficient M w c 0 := by intro i h; omega
  rw [I.all_chains]
  intro s hs
  cases s with
  | nil => exact ⟨x,trivial⟩
  | cons i s =>
    have r := q i (hs i List.mem_cons_self) s (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    obtain ⟨u,_,p,m⟩ := (branch_classes I b w c 0 l ok x (path i s)).mp (allowed_mono incl r)
    exact ⟨x,path_spells I b l x _ _ (realize_tree I b 0 l w c
      (true_realization I b 0 (l+1) w c ok) m x p)⟩

theorem semantic_complete (l : ℕ) (ok : sufficient M w c (1+l)) (width : 0 < w 0)
    (S : Set M) (h : Pointlike (positive b A l).compare I.μ S) :
    ∃ x a, (eval I b w c (1+l) 0).holds x a ∧ query w c l a S := by
  obtain ⟨x,hx⟩ := h
  have top := (start_graph I x _).mpr rfl
  let a : Col (sorts M w c 1) :=
    ⟨((),Fin.last _),(I.μ x,piAt I b w c 0 l x)⟩
  have m : (eval I b w c 1 l).holds x a :=
    all_attachments I b w c 0 l x ⟨(),I.μ x⟩ top (Fin.last _) (ok _ (by omega))
  refine ⟨x,extend I b 1 w c x a l 0,extend_true I b 1 w c x a l 0 ok
    (by rw [Nat.zero_add]; exact m),?_⟩
  intro i hi s hs
  rw [prefix_extend]
  change branch I b w c 0 l x (path i s)
  rw [branch_classes I b w c 0 l (by intro i h; omega)]
  let d := point (positive b A l) x
  refine ⟨.node d [],by simpa [vertices_node],by rw [Frame.above]; exact ⟨d,le_rfl,rfl,by simp⟩,?_⟩
  have here (z) (k : z ∈ S) : atVertex I b w c 0 l z d := by
    obtain ⟨y,e,f⟩ := hx z k
    exact ⟨y,((Classes.eq _ _ _).mpr f).symm,⟨(),z⟩,(start_graph I y _).mpr e,rfl⟩
  induction s generalizing i with
  | nil => exact .hit (here i hi) (by simp)
  | cons z s ih =>
    refine .hit (here i hi) ?_
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ih z (hs _ List.mem_cons_self) fun a ha => hs a (List.mem_cons_of_mem _ ha)

end Grid
end Covering
