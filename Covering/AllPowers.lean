module

public import Covering.ComparisonLevels

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Free

variable {A : Type} [Finite A]

def prior (b : Basis) (A : Type) [Finite A] (n : ℕ) : Comparison (Word A) :=
  Nat.casesOn n (booleanLevel b A 0).compare fun n => (positive b A n).compare

theorem prior_rel {b : Basis} {n} {x y : Word A}
    (h : (positive b A n).compare.rel x y) : (prior b A n).rel x y := by
  cases n with
  | zero => exact fun U hu => h U (pol_gap_mem hu)
  | succ n => exact (previous h).1

theorem all_powers (b : Basis) (n : ℕ) {e w v : Word A}
    (lim : Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e)) (idem : e*e=e)
    (le : (prior b A n).rel v w) : (positive b A n).compare.rel (e*w) (e*v*e) := by
  induction n with
  | zero =>
    cases b with
    | st =>
      by_cases hw : w=1
      · subst w
        simp only [one_pow] at lim
        have he : e=1 := tendsto_nhds_unique lim tendsto_const_nhds
        rw [he,one_mul,one_mul,mul_one]
        exact st_empty v
      have k := pol_stable (ST A) lim idem (v := v) (fun h => (hw h).elim) (by
        rintro U (rfl|rfl) i j h
        · contradiction
        exact mem_univ _)
      intro U hu hx
      simpa only [one_mul,mul_one] using k U hu 1 1 (by simpa only [one_mul,mul_one] using hx)
    | dd =>
      change (DD A).compare.rel v w at le
      have eq : v=1 ↔ w=1 := by
        constructor
        · exact le {1} (Or.inr (Or.inl rfl))
        exact not_imp_not.mp (le {1}ᶜ (Or.inr (Or.inr (Or.inl rfl))))
      have k := pol_stable (DD A) lim idem eq.mpr (by
        rintro U (rfl|rfl|rfl|rfl) i j h
        · contradiction
        · simp only [mem_singleton_iff,unit_iff,eq] at h ⊢
          tauto
        · simp only [mem_compl_iff,mem_singleton_iff,unit_iff,eq] at h ⊢
          tauto
        exact mem_univ _)
      intro U hu hx
      simpa only [one_mul,mul_one] using k U hu 1 1 (by simpa only [one_mul,mul_one] using hx)
  | succ n ih =>
    change (positive b A n).compare.rel v w at le
    have before := ih (prior_rel le)
    have m := all_laws (A := A) b n
    let R := (positive b A n).compare
    obtain ⟨_,_,_,comm⟩ := omega_inverse lim
    have rev : R.rel (e*v*e) (e*w) := by
      have z := m.mul (m.mul (R.refl e) le) (R.refl e)
      rwa [mul_assoc e w e,comm,← mul_assoc,idem] at z
    have k := pol_stable (bool (positive b A n)) lim idem
      (v := v) (fun h => unit_minimal b n v (h ▸ le)) (by
        intro U hu i j h
        have fw := m.mul (m.mul (R.refl i) before) (R.refl j)
        have rv := m.mul (m.mul (R.refl i) rev) (R.refl j)
        exact ((positive b A n).bool_same hu ⟨fw,rv⟩).mp h)
    unfold positive
    rw [booleanLevel_succ]
    intro U hu hx
    simpa only [one_mul,mul_one] using k U hu 1 1 (by simpa only [one_mul,mul_one] using hx)

theorem insertion_law (b : Basis) (n : ℕ) (w : Word A) :
    ∃ e, e*e=e ∧ Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e) ∧
      ∀ v, (prior b A n).rel v w → (positive b A n).compare.rel (e*w) (e*v*e) := by
  obtain ⟨e,hi,hl⟩ := omega_limit w
  exact ⟨e,hi,hl,fun _ h => all_powers b n hl hi h⟩

namespace Input
variable {M : Type} [Monoid M] (I : Input A M) (b : Basis) (n : ℕ)

theorem all_cover [Finite M] {J : Type} (acc : Option J → Set M) :
    coversWords (hierarchy b A (n+1)) (I.label ⁻¹' acc none) (fun j => I.label ⁻¹' acc (some j)) ↔
    ¬∃ f : Option J → M, (∀ i, f i ∈ acc i) ∧ Pointlike (positive b A n).compare I.μ (range f) := by
  have e (i) : trace (I.μ ⁻¹' acc i) = I.label ⁻¹' acc i := by
    ext w
    simp only [trace,mem_preimage,on_word]
  have h := (positive b A n).covering_iff word dense (I.μ ⁻¹' acc none)
    (fun j => I.μ ⁻¹' acc (some j)) (I.clopen_recognized _) (fun _ => I.clopen_recognized _)
  rw [covers_trace,(positive b A n).common_labels I.μ acc] at h
  rw [← test_trace]
  simp only [e] at h
  exact h

theorem all_chains [Finite M] (U : Set M) :
    Pointlike (positive b A n).compare I.μ U ↔
      ∀ l : List M, (∀ i ∈ l, i ∈ U) → ∃ x, (positive b A n).compare.spells I.μ x l :=
  (positive b A n).compare.point_chains I.μ (fun m => (I.fiber m).isClosed) U

variable [DecidableEq M] [Fintype M] [Fintype A] [DecidableEq A] (letters : List A) (U : Finset M)

def refuteAt := Machine.trial b letters (n+1) (Machine.constant true) (fun j : U => I.machine j.val)

theorem refute_at_spec (all : ∀ a, a ∈ letters) :
    (∃ k, I.refuteAt b n letters U k=true) ↔ ¬ Pointlike (positive b A n).compare I.μ (U : Set M) := by
  let L (i : U) := {x | I.μ x=i.val}
  have e : (fun i : U => (I.machine i.val).lang) = fun i => trace (L i) :=
    funext fun i => I.machine_fiber _
  unfold refuteAt
  rw [Machine.uniform_search b letters _ _ _ all,e,Machine.universal,← test_trace,booleanLevel_succ]
  change coversWords (traces (bool (positive b A n))) (trace (univ : Lang A)) _ ↔ _
  rw [← covers_trace,Tests.covering_iff _ _ dense _ L isClopen_univ (fun j => I.fiber j.val)]
  apply not_congr
  constructor
  · rintro ⟨x,_,h⟩
    exact ⟨x,fun s hs => h ⟨s,hs⟩⟩
  rintro ⟨x,h⟩
  exact ⟨x,mem_univ x,fun j => h j.val j.property⟩

end Input
end Free
end Covering
