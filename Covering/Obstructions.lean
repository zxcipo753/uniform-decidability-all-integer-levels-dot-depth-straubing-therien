module

public import Mathlib.Data.Set.Card
public import Covering.WeakOrder

@[expose] public section
open Set
namespace Covering

variable {C X : Type}

def piecesOf (B : Set (Tree C)) := ⋃ t ∈ B, t.pieces

def forbiddenBasis (r : C → C → Prop) (S B : Set (Tree C)) :=
  B.Finite ∧ B ⊆ Sᶜ ∧ ∀ t ∈ Sᶜ, ∃ u ∈ B, Weak r u t

theorem basis_exists {r : C → C → Prop} [IsPreorder C r] (wqo : WellQuasiOrdered r)
    (S : Set (Tree C)) : ∃ B, forbiddenBasis r S B :=
  finite_obstructions (Weak.tree_wqo wqo) Sᶜ

namespace Frame

theorem pointed_frame (F : Frame X C) (x : X) (inh : ∀ y, ∃ a, F.allows y a)
    {r : C → C → Prop} (hw : F.Weakening r)
    {B} (basis : forbiddenBasis r {t | F.above x t} B) :
    ∃ (Y : Type) (_ : Fintype Y) (G : Frame Y C) (s : Y),
      Fintype.card Y ≤ 2 ^ (piecesOf B).ncard ∧
      (∀ p, ∃ a, G.allows p a) ∧ (∀ p q, G.rel p q → G.rel q p → p=q) ∧
      ∀ t, F.above x t ↔ G.above s t := by
  classical
  let U := piecesOf B
  have fin : U.Finite := basis.1.biUnion fun t _ => t.pieces_finite
  let : Fintype U := fin.fintype
  let f (z : X) : Set U := {t | F.above z t.val}
  let Y := f '' {z | F.rel x z}
  let p (z) (hz : F.rel x z) : Y := ⟨f z,z,hz,rfl⟩
  let s := p x (F.refl x)
  let G : Frame Y C := {
    rel := fun a b => b.val ⊆ a.val
    refl := fun _ => Subset.rfl
    trans := fun h k => k.trans h
    allows := fun q a => ∃ z, F.rel x z ∧ f z=q.val ∧ F.allows z a }
  have push (t) (z) (hz : F.rel x z) (h : F.above z t) : G.above (p z hz) t := by
    revert z
    apply Tree.pieces_induction (P := fun u => ∀ z (hz : F.rel x z), F.above z u →
      G.above (p z hz) u) t
    intro a l _ ih z hz h
    rw [above] at h ⊢
    obtain ⟨y,hy,ha,hk⟩ := h
    have e := F.trans hz hy
    exact ⟨p y e,fun _ h => F.down hy h,⟨y,e,rfl,ha⟩,fun t ht => ih _ ht _ e (hk t ht)⟩
  refine ⟨Y,inferInstance,G,s,?_,?_,fun _ _ h k => Subtype.ext (Subset.antisymm k h),
    fun t => ⟨push t x (F.refl _),?_⟩⟩
  · have b := Fintype.card_le_of_injective (fun i : Y => i.val) Subtype.val_injective
    rw [Fintype.card_set,← Nat.card_eq_fintype_card (α := U),Nat.card_coe_set_eq] at b
    exact b
  · intro q
    obtain ⟨z,hz,eq⟩ := q.property
    obtain ⟨a,ha⟩ := inh z
    exact ⟨a,z,hz,eq,ha⟩
  intro h
  by_contra no
  obtain ⟨u,hu,m⟩ := basis.2.2 t no
  have gw : G.Weakening r := by
    rintro q a b ⟨z,hz,e,d⟩ k
    exact ⟨z,hz,e,hw d k⟩
  have pull : ∀ q : Y, G.above q u → ∀ z, f z=q.val → F.above z u := by
    apply Tree.pieces_induction (P := fun v => ∀ q : Y, G.above q v →
      ∀ z, f z=q.val → F.above z v) u
    intro a l hu' ih q hq z ez
    rw [above] at hq
    obtain ⟨w,hw',⟨y,_,ey,ha⟩,hk⟩ := hq
    have real : F.above y (.node a l) := by
      rw [above]
      exact ⟨y,F.refl _,ha,fun t ht => ih t ht w (hk _ ht) y ey⟩
    let i : U := ⟨.node a l,mem_iUnion₂.mpr ⟨u,hu,hu'⟩⟩
    change i ∈ f z
    rw [ez]
    apply hw'
    rw [← ey]
    exact real
  exact basis.2.1 hu (pull s (m.transport G G (fun k => k) (fun a b => gw b a) h) x rfl)

end Frame
end Covering
