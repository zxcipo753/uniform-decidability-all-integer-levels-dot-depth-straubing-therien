module

public import Covering.GridTransfer

@[expose] public section
open Set Topology
namespace Covering
namespace Grid
open Classes Free Representatives Rooted

variable {X C Y : Type} [PartialOrder X] [Preorder C]
variable (A : X → Mark C)

omit [Preorder C] in
theorem label_tree (t : Tree X) {x} (h : (original X).above x t) :
    (model A).above x (Codes.liftTree A t) := by
  revert x
  apply Tree.pieces_induction (P := fun t => ∀ {x}, (original X).above x t →
    (model A).above x (Codes.liftTree A t)) t
  intro i l _ ih x k
  rw [Frame.above] at k
  obtain ⟨z,e,hz,f⟩ := k
  obtain rfl : z=i := hz
  rw [Codes.liftTree,Frame.above]
  refine ⟨z,e,Subset.rfl,?_⟩
  intro t ht
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp ht
  exact ih j hj (f j hj)

def readsAt (P : Y → C → Prop) (r : Y) (x : X) := expands P r (A x)

/-- One template handles the root and all of its old child demands, for
any monotone interpretation of a local higher request. -/
theorem merge_at (P : Y → C → Prop)
    (mono : ∀ q a b, a ≤ b → P q a → P q b)
    {d c : X} {T : Tree (Mark C)} {q : Y} {l : List (Tree Y)}
    (atC : atClass A c T) (root : T.root=A c)
    (eqn : theta A c = {t | Weak dom t T})
    (a : (A d).val ⊆ (A c).val) (b : theta A d ⊆ theta A c)
    (hq : readsAt A P q d)
    (hk : ∀ t ∈ l, ∃ u, (original X).above d u ∧ Weak (readsAt A P) t u) :
    ∃ u : Tree X, vertices u = vertices T ∧ (original X).above c u ∧
      Weak (readsAt A P) (.node q l) u := by
  have kids : ∀ t ∈ l, ∃ u ∈ theta A d, Weak (expands P) t u := by
    intro t ht
    obtain ⟨u,h,w⟩ := hk _ ht
    refine ⟨_,label_tree A u h,Weak.compose (p := expands P) ?_ w (weak_map A u)⟩
    rintro _ _ _ m rfl
    exact m
  have joined := Rooted.combine A P mono root eqn a b hq kids
  have top : (model A).above c T := by
    cases T
    rw [atClass] at atC
    rw [Frame.above]
    exact ⟨c,le_rfl,atC.1.symm ▸ Subset.rfl,atC.2⟩
  obtain ⟨u,h,g,w⟩ := relabel _ _ _ top
  refine ⟨u,h,g,Weak.compose (p := readsAt A P) ?_ joined w⟩
  rintro y m x ⟨i,hi,k⟩ e
  exact ⟨i,e hi,k⟩


variable {W : Type} [Finite W] {S : Sorts}

def centersFor (T : Tests (Word W)) (U : Truth W S) (O : Space T → Set (Space T)) (K : ℕ) :=
  ∃ (A : Space T → Mark (Col S)) (Z : Finset (Space T)) (P : Space T → Tree (Mark (Col S))),
    (∀ z, (A z).val = U.marked T z) ∧ K = Z.sup (fun z => vertices (P z)) ∧
    (∀ z ∈ Z, atClass A z (P z) ∧ (P z).root=A z ∧ theta A z = {u | Weak dom u (P z)}) ∧
    ∀ d, ∃ z ∈ Z, d ∈ O z ∧ (A d).val ⊆ (A z).val ∧ theta A d ⊆ theta A z ∧
      ∀ k ≥ K, vertices (P z) ≤ k

theorem choose_centers (T : Tests (Word W)) (U : Truth W S) (ne : ∀ y, ∃ a, U.holds y a)
    (O : Space T → Set (Space T)) (nh : ∀ z, O z ∈ 𝓝 z) : ∃ K, centersFor T U O K := by
  have nonempty (z) : (U.marked T z).Nonempty := by
    obtain ⟨x,hx⟩ := onto T z
    obtain ⟨i,hi⟩ := ne x
    exact ⟨i,x,hx,hi⟩
  let A (z) : Mark (Col S) := ⟨_,nonempty z⟩
  have down : ∀ z a b, a ∈ (A z).val → b ≤ a → b ∈ (A z).val := by
    rintro z a b ⟨y,e,m⟩ h
    exact ⟨y,e,U.lower m h⟩
  obtain ⟨Z,P,K,k⟩ := finite_centers A down (Classes.closed T) (U.marked_closed T) O nh
  exact ⟨K,A,Z,P,fun _ => rfl,k⟩

variable {M : Type} [Monoid M] [Finite M] (I : Input W M) (b : Basis)

def agrees (n : ℕ) (w v : Sizes) := ∀ i < n, w i=v i

theorem same_upper {w v c d : Sizes} (n j) (h : agrees n w v) (k : agrees n c d) :
    (⟨sorts M w c n,eval I b w c n j⟩ : Σ S, Truth W S) =
      ⟨sorts M v d n,eval I b v d n j⟩ := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    let f (a : Σ S, Truth W S) (K G : ℕ) : Σ S, Truth W S :=
      ⟨next a.1 K G,a.2.step _ (all_laws b j) K G⟩
    change f ⟨_,eval I b w c n (j+1)⟩ (w n) (c n) = f ⟨_,eval I b v d n (j+1)⟩ (v n) (d n)
    rw [ih (j+1) (fun i hi => h i (by omega)) (fun i hi => k i (by omega)),h n (by omega),k n (by omega)]

theorem same_centers {w v c d : Sizes} (n j) (h : agrees n w v) (k : agrees n c d)
    (O K) (centers : centersFor (positive b W j) (eval I b w c n (j+1)) O K) :
    centersFor (positive b W j) (eval I b v d n (j+1)) O K := by
  let p (a : Σ S, Truth W S) := centersFor (positive b W j) a.2 O K
  change p ⟨_,eval I b v d n (j+1)⟩
  rw [← same_upper I b _ _ h k]
  exact centers

end Grid
end Covering
