module

public import Covering.Reach
public import Covering.Enumeration

@[expose] public section
open Set
namespace Covering
namespace Free
namespace Machine
variable {A J : Type} [Fintype A] [DecidableEq A] [Fintype J]
    (letters : List A) (k : ℕ) (D : Machine A) (E : J → Machine A)

def safe (F : Machine A) := decide (∃ j, F.separate (E j)=true)

def coverStage (n : ℕ) :=
  D.included (sum ((pool letters k n).filter (safe E)))

omit [DecidableEq A] in
theorem safe_spec (F) : safe E F=true ↔ ∃ j, Disjoint F.lang (E j).lang := by
  simp only [safe,decide_eq_true_eq,separate_spec]

theorem cover_search (all : ∀ a, a ∈ letters) :
    (∃ n, coverStage letters k D E n=true) ↔
    coversWords (straubing A k) D.lang (fun j => (E j).lang) := by
  classical
  have h := pool_enum letters all k
  constructor
  · rintro ⟨n,hc⟩
    rw [coverStage,included_spec] at hc
    let l := (pool letters k n).filter (safe E)
    refine ⟨(l.map lang).toFinset,?_,?_⟩
    · intro U hu
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
      obtain ⟨hd,kd⟩ := List.mem_filter.mp hd
      exact ⟨h.sound n d hd,(safe_spec E d).mp kd⟩
    intro w hw
    obtain ⟨F,hF,e⟩ := (sum_spec _ _).mp (hc hw)
    exact mem_iUnion₂.mpr ⟨_,List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,hF,rfl⟩),e⟩
  rintro ⟨F,hF,hc⟩
  have pick (i : F) := h.full _ (hF _ i.property).1
  choose n G hg he using pick
  obtain ⟨b,hb⟩ := (finite_range n).bddAbove
  refine ⟨b,?_⟩
  rw [coverStage,included_spec]
  intro w hw
  obtain ⟨U,hu,e⟩ := mem_iUnion₂.mp (hc hw)
  let i : F := ⟨U,hu⟩
  apply (sum_spec _ _).mpr
  refine ⟨G i,List.mem_filter.mpr ⟨pool_mono letters k (hb ⟨i,rfl⟩) (hg i),?_⟩,?_⟩
  · rw [safe_spec,he]
    exact (hF _ hu).2
  rw [he]
  exact e

end Machine

namespace Input
variable {A M : Type} [Monoid M] [DecidableEq M] [Fintype M] (I : Input A M)

def machine (m : M) : Machine A where
  Q := M
  start := 1
  step q i := q * I.label [i]
  final q := decide (q=m)

theorem machine_run (m : M) (w) : (I.machine m).run w = I.label w := by
  induction w using List.reverseRecOn with
  | nil => exact I.nil.symm
  | append_singleton w a ih =>
    rw [Machine.snoc,I.app,ih]
    rfl

theorem machine_fiber (m : M) :
    (I.machine m).lang = trace {x | I.μ x=m} := by
  ext w
  change (I.machine m).final ((I.machine m).run w)=true ↔ I.μ (word w)=m
  rw [I.on_word,I.machine_run]
  exact decide_eq_true_iff

variable [Fintype A] [DecidableEq A] (letters : List A) (U : Finset M)

def refuteStage := Machine.coverStage letters 3 (Machine.constant true)
  (fun j : U => I.machine j.val)

theorem refute_spec (all : ∀ a, a ∈ letters) :
    (∃ n, I.refuteStage letters U n=true) ↔
      ¬ Pointlike alphabet.P₂.compare I.μ (U : Set M) := by
  let L (i : U) := {x | I.μ x=i.val}
  have e : (fun i : U => (I.machine i.val).lang) = fun i => trace (L i) :=
    funext fun i => I.machine_fiber _
  unfold refuteStage
  rw [Machine.cover_search letters _ _ _ all,e,Machine.universal,← finite_levels,alphabet.level_three]
  change coversWords _ (trace (univ : Lang A)) _ ↔ _
  rw [← covers_trace,Tests.covering_iff _ _ dense _ L isClopen_univ (fun j => I.fiber j.val)]
  apply not_congr
  constructor
  · rintro ⟨x,_,h⟩
    exact ⟨x,fun s hs => h ⟨s,hs⟩⟩
  rintro ⟨x,h⟩
  exact ⟨x,mem_univ x,fun j => h j.val j.property⟩

theorem point_search (all : ∀ a, a ∈ letters) (hn : U.Nonempty)
    (positive : ℕ → Bool)
    (spec : (∃ n, positive n=true) ↔
      hasCertificate (insert 1 (range fun i => I.label [i])) I.alph (U : Set M)) :
    ∃ stop, search positive (I.refuteStage letters U) stop=true ↔
      Pointlike alphabet.P₂.compare I.μ (U : Set M) := by
  rw [← I.short_labels] at spec
  exact search_spec (spec.trans (I.certificate_test hn).symm) (I.refute_spec letters U all)

end Input
end Free
end Covering
