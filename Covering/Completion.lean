module

public import Covering.Observations

@[expose] public section
open Set Topology Filter
namespace Covering
namespace Free

variable {A : Type}

def indist (A : Type) (n : ℕ) : Setoid (List A) := Setoid.ker (observe n)
def Factor (A : Type) (n : ℕ) := Quotient (indist A n)

def proj (n : ℕ) (w : List A) : Factor A n := Quotient.mk _ w

theorem proj_iff (n : ℕ) {w v : List A} : proj n w=proj n v ↔ observe n w=observe n v :=
  Quotient.eq

theorem onto {n} (x : Factor A n) : ∃ w, proj n w=x := Quotient.exists_rep x

instance [Finite A] (n : ℕ) : Finite (Factor A n) := by
  let f : Factor A n → Code A n := Quotient.lift (observe n) (fun _ _ h => h)
  apply Finite.of_injective f
  intro x y
  obtain ⟨u,rfl⟩ := onto x
  obtain ⟨v,rfl⟩ := onto y
  exact (proj_iff n).mpr

def times {n} (x y : Factor A n) : Factor A n :=
  Quotient.lift₂ (s₁ := indist A n) (s₂ := indist A n) (fun u v => proj n (u++v)) (fun _ _ _ _ h k =>
    (proj_iff _).mpr (app_congr h k)) x y

instance (n : ℕ) : Monoid (Factor A n) where
  one := proj n []
  mul := times
  mul_assoc x y z := by
    obtain ⟨u,rfl⟩ := onto x
    obtain ⟨v,rfl⟩ := onto y
    obtain ⟨w,rfl⟩ := onto z
    exact congrArg (proj _) (List.append_assoc u v w)
  mul_one x := by
    obtain ⟨u,rfl⟩ := onto x
    exact congrArg (proj _) (List.append_nil u)
  one_mul x := by
    obtain ⟨u,rfl⟩ := onto x
    rfl

instance (n : ℕ) : TopologicalSpace (Factor A n) := ⊥
instance (n : ℕ) : DiscreteTopology (Factor A n) := ⟨rfl⟩
instance (n : ℕ) : ContinuousMul (Factor A n) := ⟨continuous_of_discreteTopology⟩

def diagonal (A : Type) : Submonoid ((n : ℕ) → Factor A n) where
  carrier := range (fun w n => proj n w)
  one_mem' := ⟨[],rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x++y,rfl⟩

abbrev Word (A : Type) := ↥(diagonal A).topologicalClosure

instance [Finite A] : CompactSpace (Word A) :=
  isCompact_iff_compactSpace.mp (diagonal A).isClosed_topologicalClosure.isCompact

def word (w : List A) : Word A :=
  ⟨fun n => proj n w,(diagonal A).le_topologicalClosure (show _ ∈ diagonal A from ⟨w,rfl⟩)⟩

theorem word_append (x y : List A) : word (x++y)=word x*word y := rfl

theorem dense : DenseRange (word (A := A)) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply closure_mono _ (show x.val ∈ closure ((diagonal A) : Set _) from x.property)
  rintro _ ⟨w,rfl⟩
  exact ⟨word w,⟨w,rfl⟩,rfl⟩

def coord (n : ℕ) (x : Word A) := x.val n

theorem cont (n : ℕ) : Continuous (coord (A := A) n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem cylinder (n : ℕ) (x : Word A) : IsClopen {y | coord n x=coord n y} :=
  (isClopen_discrete {z | coord n x=z}).preimage (cont n)

theorem approx (x : Word A) (n : ℕ) : ∃ w, coord n x=proj n w :=
  dense.exists_mem_open (cylinder n x).isOpen ⟨x,rfl⟩

theorem coord_lower {i j : ℕ} (le : i ≤ j) {x y : Word A} (eq : coord j x=coord j y) :
    coord i x=coord i y := by
  obtain ⟨u,hi,hj⟩ := dense.exists_mem_open
    ((cylinder i x).isOpen.inter (cylinder j x).isOpen) ⟨x,rfl,rfl⟩
  obtain ⟨v,ki,kj⟩ := dense.exists_mem_open
    ((cylinder i y).isOpen.inter (cylinder j y).isOpen) ⟨y,rfl,rfl⟩
  have h : proj j u=proj j v := Eq.trans (Eq.symm hj) (eq.trans kj)
  exact Eq.trans hi (((proj_iff i).mpr (forget le ((proj_iff j).mp h))).trans (Eq.symm ki))

theorem cylinder_basis (x : Word A) (U : Set (Word A)) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ n, ∀ y, coord n x=coord n y → y ∈ U := by
  by_contra! neg
  choose y hy hno using neg
  have lim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro i
    rw [nhds_discrete,tendsto_pure]
    exact (eventually_ge_atTop i).mono fun n hn => (coord_lower hn (hy n)).symm
  obtain ⟨i,hi⟩ := (lim.eventually (ho.mem_nhds hx)).exists
  exact hno i hi

def precision (A : Type) : Precision (Word A) where
  near n x y := coord n x=coord n y
  refl _ _ := rfl
  symm h := h.symm
  trans h k := h.trans k
  weaken h e := coord_lower h e
  mul h k := congrArg₂ (· * ·) h k
  opens n x := (cylinder n x).isOpen
  basis := cylinder_basis

theorem injective : Function.Injective (word (A := A)) := by
  intro u v h
  obtain ⟨n,hn⟩ := isolates u
  exact (hn v ((proj_iff n).mp (congrArg (coord n) h))).symm

theorem isolated (u : List A) : IsOpen {word u} := by
  obtain ⟨n,hn⟩ := isolates u
  have eq : {word u} = {y | coord n (word u)=coord n y} := by
    ext x
    constructor
    · rintro rfl
      rfl
    intro e
    by_contra h
    have ho := (cylinder n (word u)).isOpen.inter (isClosed_singleton (x := word u)).isOpen_compl
    obtain ⟨v,hv,ne⟩ := dense.exists_mem_open ho ⟨x,e,h⟩
    exact ne (congrArg word (hn v ((proj_iff n).mp hv)))
  rw [eq]
  exact (cylinder n (word u)).isOpen

end Free
end Covering
