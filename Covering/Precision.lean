module

public import Covering.Rank
public import Mathlib.Topology.Sequences

@[expose] public section
open Set Filter Topology
namespace Covering

variable {W D B : Type} [TopologicalSpace W] [Monoid W]

structure Precision (W : Type) [TopologicalSpace W] [Monoid W] where
  near : ℕ → W → W → Prop
  refl : ∀ n x, near n x x
  symm : ∀ {n x y}, near n x y → near n y x
  trans : ∀ {n x y z}, near n x y → near n y z → near n x z
  weaken : ∀ {i j x y}, i ≤ j → near j x y → near i x y
  mul : ∀ {n x y u v}, near n x y → near n u v → near n (x*u) (y*v)
  opens : ∀ n x, IsOpen {y | near n x y}
  basis : ∀ x U, IsOpen U → x ∈ U → ∃ n, ∀ y, near n x y → y ∈ U

namespace Precision
variable (R : Precision W)

theorem track {x : W} {s t : ℕ → W} {d : ℕ → ℕ}
    (hd : Tendsto d atTop atTop) (hs : Tendsto s atTop (𝓝 x))
    (h : ∀ i, R.near (d i) (s i) (t i)) : Tendsto t atTop (𝓝 x) := by
  rw [tendsto_nhds]
  intro U ho hx
  obtain ⟨n,hn⟩ := R.basis x U ho hx
  filter_upwards [hd.eventually (eventually_ge_atTop n),
    hs.eventually ((R.opens n x).mem_nhds (R.refl _ _))] with i hi he
  exact hn _ (R.trans he (R.weaken hi (h i)))

omit [Monoid W] in
theorem local_bound [Finite D] [PartialOrder D] (P : W → D)
    (hc : ∀ d, IsClosed {w | d ≤ P w}) (x : W) :
    ∀ᶠ y in 𝓝 x, P y ≤ P x := by
  have cl : IsClosed {w | ¬ P w ≤ P x} := by
    let I := {d : D // ¬d ≤ P x}
    have eq : {w | ¬ P w ≤ P x} = ⋃ d : I, {w | d.val ≤ P w} := by
      ext w
      constructor
      · exact fun h => mem_iUnion.mpr ⟨⟨P w,h⟩,le_rfl⟩
      intro h e
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact i.property (le_trans hi e)
    rw [eq]
    exact isClosed_iUnion_of_finite fun i => hc _
  filter_upwards [cl.isOpen_compl.mem_nhds (show x ∈ {w | ¬ P w ≤ P x}ᶜ from
    fun h => h le_rfl)] with y hy
  exact Classical.byContradiction hy

theorem bound_ball [Finite D] [PartialOrder D] (P : W → D)
    (hc : ∀ d, IsClosed {w | d ≤ P w}) (x : W) :
    ∃ n, ∀ y, R.near n x y → P y ≤ P x := by
  obtain ⟨U,hs,ho,hx⟩ := mem_nhds_iff.mp (local_bound P hc x)
  obtain ⟨n,hn⟩ := R.basis x U ho hx
  exact ⟨n,fun y hy => hs (hn y hy)⟩

variable [CompactSpace W] [FirstCountableTopology W]

omit [Monoid W] in
theorem uniform_finite {I : Type} [Finite I] (p : ℕ → I → Prop)
    (up : ∀ i j, i ≤ j → ∀ a, p i a → p j a) (h : ∀ a, ∃ i, p i a) :
    ∃ i, ∀ a, p i a := by
  choose f hf using h
  obtain ⟨i,hi⟩ := (finite_range f).bddAbove
  exact ⟨i,fun a => up _ _ (hi ⟨a,rfl⟩) a (hf a)⟩

theorem uniform_local (p : ℕ → W → Prop)
    (localH : ∀ x, ∃ n, ∀ i, n ≤ i → ∀ u, R.near n x u → p i u) :
    ∃ n, ∀ i, n ≤ i → ∀ x, p i x := by
  by_contra! neg
  choose f hle g hg using neg
  obtain ⟨x,φ,hφ,hl⟩ := CompactSpace.tendsto_subseq g
  obtain ⟨n,hn⟩ := localH x
  obtain ⟨k,hk,he⟩ := ((hφ.tendsto_atTop.eventually (eventually_ge_atTop n)).and
    (hl.eventually ((R.opens n x).mem_nhds (R.refl _ _)))).exists
  exact hg _ (hn _ (hk.trans (hle _)) _ he)

variable [ContinuousMul W]

theorem uniform_split (op : IsOpenMap (fun p : W × W => p.1*p.2)) (l : ℕ) :
    ∃ k, l ≤ k ∧ ∀ x y w, R.near k (x*y) w →
      ∃ a b, w=a*b ∧ R.near l x a ∧ R.near l y b := by
  by_contra! neg
  choose x y w hw hno using fun n => neg (l+n) (Nat.le_add_right _ n)
  obtain ⟨⟨a,b⟩,φ,hφ,hl⟩ := CompactSpace.tendsto_subseq fun n => (x n,y n)
  have hx : Tendsto (x ∘ φ) atTop (𝓝 a) := hl.fst_nhds
  have hy : Tendsto (y ∘ φ) atTop (𝓝 b) := hl.snd_nhds
  have hw' : Tendsto (w ∘ φ) atTop (𝓝 (a*b)) :=
    R.track (d := fun i => l+φ i)
      (tendsto_atTop_mono (fun _ => Nat.le_add_left _ _) hφ.tendsto_atTop)
      (hx.mul hy) (fun i => hw (φ i))
  have ho := op _ ((R.opens l a).prod (R.opens l b))
  have e := hw'.eventually (ho.mem_nhds ⟨(a,b),⟨R.refl _ _,R.refl _ _⟩,rfl⟩)
  obtain ⟨i,⟨⟨u,v⟩,⟨hu,hv⟩,h⟩,hi,hj⟩ := (e.and
    ((hx.eventually ((R.opens l a).mem_nhds (R.refl _ _))).and
    (hy.eventually ((R.opens l b).mem_nhds (R.refl _ _))))).exists
  exact hno (φ i) u v h.symm (R.trans (R.symm hi) hu) (R.trans (R.symm hj) hv)

end Precision
end Covering
