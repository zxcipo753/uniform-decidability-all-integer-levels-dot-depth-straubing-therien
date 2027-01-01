module

public import Covering.Rooted
public import Covering.Caps

@[expose] public section
open Set Topology
namespace Covering
namespace Rooted

variable {C X Y : Type} [PartialOrder X] [Preorder C] [Finite C]
    [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (A : X → Mark C) (down : ∀ x a b, a ∈ (A x).val → b ≤ a → b ∈ (A x).val)
    (cl : IsClosed {p : X × X | p.1 ≤ p.2}) (ha : ∀ a, IsClosed {x | a ∈ (A x).val})

include down cl ha in
theorem nearby (c : X) :
    ∃ U : Set X, IsOpen U ∧ c ∈ U ∧
      ∀ d ∈ U, (A d).val ⊆ (A c).val ∧ theta A d ⊆ theta A c := by
  obtain ⟨V,hv,cv,f⟩ := persistent (r := Eq) (Finite.wellQuasiOrdered _)
    (fun x a => a ∈ (A x).val) ha (by rintro _ _ _ rfl h; exact h) c
  have closed (t) : IsClosed {x | (model A).above x t} :=
    (model A).above_closed cl (mark_closed A ha) t
  have weak (p t u) (m : Weak dom t u) (h : (model A).above p u) : (model A).above p t :=
    m.transport _ _ (fun k => k) (fun a b => weakens A down b a) h
  obtain ⟨W,hw,cw,g⟩ := persistent (Weak.tree_wqo (r := dom (C := C))
    (Finite.wellQuasiOrdered _)) (model A).above closed weak c
  exact ⟨V ∩ W,hv.inter hw,⟨cv,cw⟩,fun d hd => ⟨fun _ => f d hd.1 _,fun _ => g d hd.2 _⟩⟩

def expands (support : Y → C → Prop) (q : Y) (m : Mark C) :=
  ∃ a ∈ m.val, support q a

omit [Finite C] [TopologicalSpace X] [T2Space X] [CompactSpace X] in
theorem combine (support : Y → C → Prop)
    (mono : ∀ q a b, a ≤ b → support q a → support q b)
    {c d : X} {T : Tree (Mark C)} {q : Y} {l : List (Tree Y)}
    (root : T.root=A c) (eq : theta A c = {t | Weak dom t T})
    (a : (A d).val ⊆ (A c).val) (b : theta A d ⊆ theta A c)
    (hq : expands support q (A d))
    (hk : ∀ t ∈ l, ∃ u ∈ theta A d, Weak (expands support) t u) :
    Weak (expands support) (.node q l) T := by
  cases T with
  | node m k =>
    change m=A c at root
    obtain rfl := root
    obtain ⟨i,hi,e⟩ := hq
    apply Weak.hit ⟨i,a hi,e⟩
    intro t ht
    obtain ⟨u,hu,h⟩ := hk t ht
    have m := b hu
    rw [eq] at m
    refine Weak.compose (r := expands support) (s := dom) (p := expands support) ?_ h m
    rintro y f g ⟨j,hj,p⟩ n
    obtain ⟨v,hv,le⟩ := n _ hj
    exact ⟨v,hv,mono y j v le p⟩

include down cl ha in
theorem finite_centers (O : X → Set X) (nh : ∀ x, O x ∈ 𝓝 x) :
    ∃ (Z : Finset X) (T : X → Tree (Mark C)) (K : ℕ),
      K = Z.sup (fun c => vertices (T c)) ∧
      (∀ c ∈ Z, atClass A c (T c) ∧ (T c).root=A c ∧
        theta A c = {u | Weak dom u (T c)}) ∧
      ∀ d, ∃ c ∈ Z, d ∈ O c ∧ (A d).val ⊆ (A c).val ∧ theta A d ⊆ theta A c ∧
        ∀ k ≥ K, vertices (T c) ≤ k := by
  classical
  choose B hB using finite_basis A
  choose T hT using fun c => specified_root A down cl ha c (hB c)
  choose V hv cv f using nearby A down cl ha
  let U (c) := V c ∩ interior (O c)
  obtain ⟨Z,hz⟩ := isCompact_univ.elim_finite_subcover U
    (fun c => (hv c).inter isOpen_interior) (fun d _ =>
      mem_iUnion.mpr ⟨d,cv d,mem_interior_iff_mem_nhds.mpr (nh d)⟩)
  refine ⟨Z,T,_,rfl,fun c _ => ⟨(hT c).1,(hT c).2.1,(hT c).2.2.1⟩,?_⟩
  intro d
  obtain ⟨c,hc,m⟩ := mem_iUnion₂.mp (hz (mem_univ d))
  exact ⟨c,hc,interior_subset m.2,(f c d m.1).1,(f c d m.1).2,
    fun _ le => le_trans (Finset.le_sup (f := fun c => vertices (T c)) hc) le⟩

end Rooted
end Covering
