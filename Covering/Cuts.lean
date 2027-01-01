module

public import Covering.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import Mathlib.Data.List.Infix

@[expose] public section
open Set Filter Topology
namespace Covering
variable {A W : Type} [Monoid W] [TopologicalSpace W]

/-- Structural data used about the completion, before any cut conclusions. -/
structure Words (A W : Type) [Monoid W] [TopologicalSpace W] where
  word : List A → W
  nil : word [] = 1
  append : ∀ u v, word (u++v) = word u * word v
  inj : Function.Injective word
  dense : DenseRange word
  isolated : ∀ u, IsOpen {word u}
  openMul : IsOpenMap (fun p : W × W => p.1*p.2)

def Equidivisible (W : Type) [Monoid W] : Prop :=
  ∀ {x y u v : W}, x*y = u*v → ∃ z, (x=u*z ∧ v=z*y) ∨ (u=x*z ∧ y=z*v)

namespace Words
variable (D : Words A W) [FirstCountableTopology W]
include D

theorem lift_cuts {x y : W} {w : ℕ → W} (h : Tendsto w atTop (𝓝 (x*y))) :
    ∃ a b : ℕ → W, (∀ n, a n * b n = w n) ∧ Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 y) := by
  classical
  have low := lowerHemicontinuous_iff.mp (isOpenMap_iff_lowerHemicontinuous.mp D.openMul) (x*y)
  obtain ⟨s,hs,ht⟩ := low.exists_seq_tendsto h (y₀ := (x,y)) rfl
  let f (n : ℕ) : W × W := if (s n).1*(s n).2 = w n then s n else (1,w n)
  have lim : Tendsto f atTop (𝓝 (x,y)) := ht.congr' (hs.mono fun n hn =>
    (ite_eq_left (show (s n).1*(s n).2 = w n from hn)).symm)
  refine ⟨fun n => (f n).1,fun n => (f n).2,?_,lim.fst_nhds,lim.snd_nhds⟩
  intro n
  simp only [f]
  split
  · assumption
  simp

theorem approximation (x : W) : ∃ s : ℕ → List A, Tendsto (D.word ∘ s) atTop (𝓝 x) := by
  obtain ⟨u,hu,h⟩ := mem_closure_iff_seq_limit.mp (D.dense x)
  choose s hs using hu
  exact ⟨s,by rwa [show D.word ∘ s = u from funext hs]⟩

variable [T2Space W] [ContinuousMul W]

theorem finite_cut {x y : W} {w : List A} (h : x*y = D.word w) :
    ∃ a b, a++b = w ∧ D.word a = x ∧ D.word b = y := by
  obtain ⟨u,hu⟩ := D.approximation x
  obtain ⟨v,hv⟩ := D.approximation y
  let cut (i : Fin (w.length+1)) := (D.word (w.take i.val),D.word (w.drop i.val))
  have hm : Tendsto (fun n => D.word (u n ++ v n)) atTop (𝓝 (D.word w)) := by
    simp only [D.append,← h]
    exact hu.mul hv
  have he : ∀ᶠ n in atTop, (D.word (u n),D.word (v n)) ∈ range cut := by
    filter_upwards [hm.eventually ((D.isolated w).mem_nhds rfl)] with n hn
    have e : u n ++ v n = w := D.inj hn
    have b : (u n).length < w.length+1 := by simp only [← e,List.length_append]; omega
    refine ⟨⟨(u n).length,b⟩,?_⟩
    simp [cut,← e]
  obtain ⟨i,hi⟩ := (finite_range cut).isClosed.mem_of_tendsto (hu.prodMk_nhds hv) he
  exact ⟨w.take i.val,w.drop i.val,List.take_append_drop _ _,congrArg Prod.fst hi,
    congrArg Prod.snd hi⟩

variable [CompactSpace W]

omit D [FirstCountableTopology W] in
theorem closed_comparable :
    IsClosed {p : (W × W) × W × W | ∃ z,
      (p.1.1=p.2.1*z ∧ p.2.2=z*p.1.2) ∨ (p.2.1=p.1.1*z ∧ p.1.2=z*p.2.2)} := by
  apply closed_some
  exact ((isClosed_eq continuous_fst.fst.fst (continuous_fst.snd.fst.mul continuous_snd)).inter
    (isClosed_eq continuous_fst.snd.snd (continuous_snd.mul continuous_fst.fst.snd))).union
    ((isClosed_eq continuous_fst.snd.fst (continuous_fst.fst.fst.mul continuous_snd)).inter
    (isClosed_eq continuous_fst.fst.snd (continuous_snd.mul continuous_fst.snd.snd)))

theorem equidivisible : Equidivisible W := by
  intro x y u v e
  obtain ⟨w,hw⟩ := D.approximation (x*y)
  obtain ⟨a,b,hab,ha,hb⟩ := D.lift_cuts hw
  rw [e] at hw
  obtain ⟨c,d,hcd,hc,hd⟩ := D.lift_cuts hw
  apply (closed_comparable (W := W)).mem_of_tendsto
    ((ha.prodMk_nhds hb).prodMk_nhds (hc.prodMk_nhds hd))
  apply Eventually.of_forall
  intro n
  obtain ⟨i,j,hij,hi,hj⟩ := D.finite_cut (w := w n) (hab n)
  obtain ⟨k,l,hkl,hk,hl⟩ := D.finite_cut (w := w n) (hcd n)
  rcases List.append_eq_append_iff.mp (hij.trans hkl.symm) with ⟨m,rfl,rfl⟩|⟨m,rfl,rfl⟩
  · exact ⟨D.word m,Or.inr ⟨by simp [← hi,← hk,D.append],by simp [← hj,← hl,D.append]⟩⟩
  exact ⟨D.word m,Or.inl ⟨by simp [← hi,← hk,D.append],by simp [← hj,← hl,D.append]⟩⟩

end Words
end Covering
