module

public import Covering.GridStages

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free

structure Truth (A : Type) (S : Sorts) where
  F : S.V → Word A → S.B → Prop
  closed : ∀ g b, IsClosed {x | F g x b}
  down : ∀ g {x a b}, F g x b → a ≤ b → F g x a
  cuts : ∀ g, cutData (F g)

variable {A M : Type} {S T : Sorts}
namespace Truth
variable (U : Truth A S)

def holds (x : Word A) (a : Col S) := generated (U.F a.tag) x a.data

theorem lower {x a b} (m : U.holds x b) (h : a ≤ b) : U.holds x a := by
  unfold holds
  rw [h.1]
  exact (generated_table _).down m h.2

theorem fiber (a) : IsClosed {x | U.holds x a} := (generated_table _).closed _

theorem laws [Finite A] : ColorLaws U.holds times := by
  constructor
  · rintro x y a b c ⟨e,f,k⟩ h m
    unfold holds at *
    rw [← e] at h
    rw [← f] at m
    exact (generated_table _).down ((generated_table _).mul h m) k
  intro x y a h
  obtain ⟨i,j,hi,hj,k⟩ := generated_cuts (U.F a.tag) S.mono (U.cuts _) h x y rfl
  exact ⟨⟨a.tag,i⟩,⟨a.tag,j⟩,hi,hj,rfl,rfl,k⟩

variable (R : Comparison (Word A))

def above (x : Word A) : Scene S where
  X := Word A
  F := ⟨R.rel,R.refl,R.trans,fun y a => ∃ z, R.Same y z ∧ U.holds z a⟩
  start := {x}
  lower := fun ⟨z,h,k⟩ m => ⟨z,h,U.lower k m⟩

def profile (K : ℕ) (x) := (U.above R x).read K

theorem interpretation (x) (t) (y : Word A) : (U.above R x).marks.above y t ↔
    satisfies R U.holds y t := by
  revert y
  apply Tree.pieces_induction (P := fun t => ∀ y : Word A,
    (U.above R x).marks.above y t ↔ satisfies R U.holds y t) t
  intro a l _ ih y
  erw [Frame.above,satisfies]
  constructor
  · rintro ⟨z,h,⟨ne,hc⟩,k⟩
    exact ⟨ne,z,h,hc,fun u hu => (ih u hu z).mp (k u hu)⟩
  rintro ⟨ne,z,h,hc,k⟩
  exact ⟨z,h,⟨ne,hc⟩,fun u hu => (ih u hu z).mpr (k u hu)⟩

theorem profile_eq (K x) : (U.profile R K x).val = profileAt R U.holds K x := by
  ext t
  constructor
  · rintro ⟨sz,y,hy,k⟩
    have e : (y : Word A)=x := hy
    exact ⟨sz,e ▸ (U.interpretation R x t y).mp k⟩
  rintro ⟨sz,h⟩
  exact ⟨sz,x,rfl,(U.interpretation R x t x).mpr h⟩

variable [Finite A]

theorem test_closed (t : Test S) : IsClosed {x | satisfies R U.holds x t} := by
  apply Tree.pieces_induction (P := fun u => IsClosed {x | satisfies R U.holds x u}) t
  intro a l _ ih
  by_cases hn : a.Nonempty
  · simp only [satisfies,hn,true_and]
    apply closed_some
    apply IsClosed.inter (R.closed_rel continuous_fst continuous_snd)
    apply IsClosed.inter
    · apply closed_all
      intro i
      apply closed_all
      intro _
      apply closed_some
      exact (R.closed_same continuous_fst.snd continuous_snd).inter
        ((U.fiber i).preimage continuous_snd)
    exact closed_all fun u => closed_all fun hu => (ih u hu).preimage continuous_snd
  simp [satisfies,hn]

theorem upper_closed (K) (d : D S K) : IsClosed {x | d ≤ U.profile R K x} := by
  have eq : {x | d ≤ U.profile R K x} = {x | ∀ t ∈ d.val, satisfies R U.holds x t} := by
    ext x
    change d.val ⊆ (U.profile R K x).val ↔ _
    rw [U.profile_eq]
    exact ⟨fun h _ ht => (h ht).2,fun h t ht => ⟨(d.property.1 t ht).1,h t ht⟩⟩
  rw [eq]
  exact closed_all fun t => closed_all fun _ => U.test_closed R t

variable (law : ProductLaws R)

include law in
theorem multiplicative (K x y) :
    U.profile R K (x*y)=U.profile R K x * U.profile R K y := by
  apply Subtype.ext
  rw [exact_product,U.profile_eq,U.profile_eq,U.profile_eq]
  exact profile_product law U.laws K x y

def step (law : ProductLaws R) (K G : ℕ) : Truth A (next S K G) where
  F g := seeds (U.F g.1) (U.profile R K) g.2.val
  closed g := seeds_closed (U.F g.1) (U.profile R K) (fun h k => U.down g.1 h k) (U.closed g.1) (U.upper_closed R K) product_mono g.2.val
  down _ := fun ⟨b,h,k⟩ m => ⟨b,h,m.trans k⟩
  cuts g := down_cuts _ (slice_cuts _ _ S.mono product_mono (U.multiplicative R law K)
    (U.cuts g.1) g.2.val)

variable {K G : ℕ}

theorem step_iff (g : S.V) (n : Fin (G+1)) (x a) (d : D S K) :
    (U.step R law K G).holds x ⟨(g,n),(a,d)⟩ ↔
    bothStages (U.F g) (U.profile R K) n.val x a d :=
  seeds_hull _ _ _ _ (a,d)

include law in
theorem attach (g : S.V) (n : Fin (G+1)) (x a) (h : U.holds x ⟨g,a⟩)
    (big : Nat.card (D S K) ≤ n.val) :
    (U.step R law K G).holds x ⟨(g,n),(a,U.profile R K x)⟩ :=
  (U.step_iff R law g n x a _).mpr
    (full_profile _ _ S.mono product_mono (U.closed g) (U.upper_closed R K)
      (U.multiplicative R law K) h _ ((heightJ_card _).trans big))

theorem project_step (g : S.V) (n : Fin (G+1)) (x a) (d : D S K)
    (h : (U.step R law K G).holds x ⟨(g,n),(a,d)⟩) :
    U.holds x ⟨g,a⟩ ∧ d ≤ U.profile R K x :=
  inside _ _ (U.upper_closed R K) (U.multiplicative R law K) product_mono
    ((U.step_iff R law g n x a d).mp h)

end Truth

variable (M) [Monoid M] [Finite M]

def top : Sorts where
  V := Unit
  B := M
  grades := inferInstance
  fin := inferInstance
  mon := inferInstance
  ord := { le := Eq, le_refl := fun _ => rfl, le_trans := fun _ _ _ => Eq.trans,
           le_antisymm := fun _ _ e _ => e }
  mono := fun h k => congrArg₂ (· * ·) h k

variable {M} [Finite A] (I : Input A M)

noncomputable def initial : Truth A (top M) where
  F _ := atomGraph (words A) I.μ
  closed _ m := (atoms_closed (words A)).inter (I.fiber m).isClosed
  down _ := fun ⟨h,k⟩ e => ⟨h,k.trans (Eq.symm e)⟩
  cuts _ := atomic_cuts (B := (top M).B) I.μ I.mul

theorem start_graph (x : Word A) (m : M) :
    (initial I).holds x ⟨(),m⟩ ↔ I.μ x=m := by
  constructor
  · intro h
    have c : ClosedTable (fun y (a : (top M).B) => I.μ y=a) :=
      ⟨fun a => (I.fiber a).isClosed,fun {y z i j} e f => (I.mul y z).trans
        (congrArg₂ (· * ·) e f),fun e k => e.trans (Eq.symm k)⟩
    exact h _ c fun _ _ k => k.2
  rintro rfl T t k
  exact graph_hull (words A) I.μ I.mul (fun a => (I.fiber a).isClosed) x T
    ⟨t.closed,t.mul⟩ k

end Grid
end Covering
