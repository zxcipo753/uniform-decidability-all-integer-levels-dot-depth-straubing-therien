module

public import Covering.GridGrade
public import Covering.Representatives
public import Covering.Centers

@[expose] public section
open Set Topology
namespace Covering
namespace Grid

namespace Classes
variable {W : Type} [TopologicalSpace W] (T : Tests W)

open scoped Classical in
noncomputable def bits (x : W) (i : T.sets) : Bool := decide (x ∈ i.val)

abbrev Space := ↥(range (bits T))

noncomputable def point (x : W) : Space T := ⟨bits T x,x,rfl⟩

theorem onto (c : Space T) : ∃ x, point T x=c := by
  obtain ⟨x,h⟩ := c.property
  exact ⟨x,Subtype.ext h⟩

theorem continuous_bits : Continuous (bits T) := by
  classical
  apply continuous_pi
  intro i
  rw [continuous_bool_rng true]
  have e : (fun x => bits T x i) ⁻¹' {true} = i.val := by ext; simp [bits]
  rw [e]
  exact T.clopen _ i.property

theorem cont : Continuous (point T) := (continuous_bits T).subtype_mk _

theorem order (x y : W) : point T x ≤ point T y ↔ T.compare.rel x y := by
  classical
  change (∀ i : T.sets, bits T x i ≤ bits T y i) ↔ ∀ U ∈ T.sets, x ∈ U → y ∈ U
  simp only [Bool.le_iff_imp,bits,decide_eq_true_eq,Subtype.forall]

theorem eq (x y : W) : point T x = point T y ↔ T.compare.Same x y := by
  rw [le_antisymm_iff,order,order]
  rfl

variable [CompactSpace W]
instance : CompactSpace (Space T) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_bits T))

theorem closed : IsClosed {p : Space T × Space T | p.1 ≤ p.2} := by
  have e : {p : Space T × Space T | p.1 ≤ p.2} =
      (fun z : W × W => (point T z.1,point T z.2)) '' {z | T.compare.rel z.1 z.2} := by
    ext ⟨c,d⟩
    constructor
    · intro h
      obtain ⟨x,rfl⟩ := onto T c
      obtain ⟨y,rfl⟩ := onto T d
      exact ⟨(x,y),(order T x y).mp h,rfl⟩
    rintro ⟨⟨x,y⟩,h,e⟩
    exact e ▸ (order T x y).mpr h
  rw [e]
  exact (T.compare.closed.isCompact.image
    (((cont T).comp continuous_fst).prodMk ((cont T).comp continuous_snd))).isClosed

/-- Uniformize a wordwise transfer over every representative of the class. -/
theorem uniform (move : W → W → ℕ → Prop)
    (mono : ∀ x y k l, k ≤ l → move x y k → move x y l)
    (near : ∀ y, ∃ (U : Set W) (k : ℕ), IsOpen U ∧ y ∈ U ∧ ∀ x ∈ U, move x y k)
    (c : Space T) :
    ∃ (O : Set (Space T)) (N : ℕ), O ∈ 𝓝 c ∧
      ∀ x, point T x ∈ O → ∃ y, point T y=c ∧ move x y N := by
  classical
  let Y := {y | point T y=c}
  have cl : IsClosed Y := isClosed_eq (cont T) continuous_const
  choose U k h using near
  obtain ⟨s,sub⟩ := cl.isCompact.elim_finite_subcover (fun y : Y => U y.val)
    (fun y => (h y.val).1) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,(h y).2.1⟩)
  let V := ⋃ y ∈ s, U y.val
  have op : IsOpen V := isOpen_biUnion fun y _ => (h y.val).1
  let O := (point T '' Vᶜ)ᶜ
  have ho : IsOpen O := (op.isClosed_compl.isCompact.image (cont T)).isClosed.isOpen_compl
  have m : c ∈ O := fun ⟨x,hx,e⟩ => hx (sub e)
  refine ⟨O,s.sup (fun y => k y.val),ho.mem_nhds m,?_⟩
  intro x hx
  have xv : x ∈ V := by_contra fun z => hx ⟨x,z,rfl⟩
  obtain ⟨y,hy,g⟩ := mem_iUnion₂.mp xv
  exact ⟨y.val,y.property,mono _ _ _ _ (Finset.le_sup (f := fun y => k y.val) hy)
    ((h y.val).2.2 x g)⟩

end Classes

variable {M : Type} [Monoid M] [Finite M] {A : Type} [Finite A]
open Free Classes Representatives Dictionary

def sufficient (M : Type) [Monoid M] [Finite M] (w c : Sizes) (n : ℕ) :=
  ∀ i < n, Nat.card (Piece M c i w) ≤ c i

theorem previous_grid {w c : Sizes} {n} (h : sufficient M w c (n+1)) :
    sufficient M w c n := fun i hi => h i (Nat.lt_succ_of_lt hi)

variable (I : Input A M) (b : Basis) (w c : Sizes) (n j : ℕ)

theorem nonempty_at (ok : sufficient M w c n) (x : Word A) :
    ∃ a, (eval I b w c n j).holds x a := by
  induction n generalizing j with
  | zero => exact ⟨⟨(),I.μ x⟩,(start_graph I x _).mpr rfl⟩
  | succ n ih =>
    obtain ⟨a,h⟩ := ih (j+1) (previous_grid ok)
    exact ⟨_,all_attachments I b w c n j x a h (Fin.last _) (ok n (Nat.lt_succ_self _))⟩

end Grid
end Covering
