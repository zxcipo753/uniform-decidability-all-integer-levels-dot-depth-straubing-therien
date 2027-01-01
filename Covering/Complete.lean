module

public import Covering.Setup

@[expose] public section
open Set
namespace Covering
namespace Setting

variable {A W M X : Type} [Monoid W] [TopologicalSpace W] [Monoid M]
variable (S : Setting A W M) {G : Frame X (Color M)} {K : ℕ}

def recorded (G : Frame X (Color M)) (K : ℕ) (k : Fin (H M + 1))
    (w : W) (b : M × Families M) (L : Lower M) :=
  S.μ w=b.1 ∧ Table S.atoms S.alph G K ⟨b.1,b.2,k⟩ L

theorem recorded_sat (k : Fin (H M + 1)) :
    Saturated (lowerAlg M K) (S.recorded G K k) := by
  constructor
  · intro b L
    by_cases h : Table S.atoms S.alph G K ⟨b.1,b.2,k⟩ L
    · simp only [recorded,h,and_true]
      exact S.fibers _
    simp [recorded,h]
  · rintro x y b c i j ⟨hx,hi⟩ ⟨hy,hj⟩
    exact ⟨by rw [S.mul,hx,hy]; rfl,.mul hi hj ⟨rfl,rfl,rfl,le_rfl⟩⟩
  rintro x b i j ⟨hx,hi⟩ hv h
  exact ⟨hx,.relax hi rfl le_rfl le_rfl hv h⟩

variable {σ : W → X} (proj : S.Projection G σ)
include proj

theorem stage_record (k : Fin (H M + 1)) (n : ℕ)
    (base : ∀ x E, S.sources k.val x E →
      Table S.atoms S.alph G K ⟨S.μ x,E,k⟩ (S.Pval K x))
    {w : W} {b : M × Families M} {L : Lower M}
    (h : stages (lowerAlg M K) (S.graph k.val) (S.Pval K) n w b L) :
    S.recorded G K k w b L := by
  refine stages_elim (S.recorded_sat k) ?_ ?_ n h
  · rintro x ⟨m,E⟩ i ⟨he,hf⟩ hi hl
    change S.μ x=m at he
    subst m
    exact ⟨rfl,.relax (base _ _ hf) rfl le_rfl le_rfl hi hl⟩
  rintro x ⟨m,E⟩ i ⟨he,hrec⟩ _ hb hi
  have hm : m*m=m := congrArg Prod.fst hb
  have hE : E*E=E := congrArg Prod.snd hb
  change S.μ x=m at he
  subst m
  exact ⟨rfl,.lower hrec hm hE hi (S.valid_P _ _)
    (fun t ht => ⟨σ x,S.P_maps proj ht⟩) (S.P_alph _ _)⟩

variable [Finite M]

theorem lift_grade (low : S.lowerFull K) (k : Fin (H M + 1))
    (base : ∀ x E, S.sources k.val x E →
      Table S.atoms S.alph G K ⟨S.μ x,E,k⟩ (S.Pval K x))
    {w : W} {E : Families M} (h : S.atLevel k.val w E) :
    Table S.atoms S.alph G K ⟨S.μ w,E,k⟩ (S.Pval K w) := by
  obtain ⟨F,hF,hgen⟩ := hull_lower Families.mul_mono S.μ S.mul S.fibers (S.from_sources _ h)
  have ht := low k.val (Nat.le_of_lt_succ k.isLt) w (S.μ w,F) hgen
  have hr := S.stage_record proj k _ base ht
  exact .relax hr.2 rfl le_rfl hF (S.valid_P _ _) Subset.rfl

variable [FirstCountableTopology W] [CompactSpace W] [T2Space W] [ContinuousMul W]
variable (hi : upperFull S.D S.hi S.μ) (lo : S.lowerFull K)
include hi lo

theorem complete_grade (k : ℕ) (hk : k < H M + 1) {w : W} {E : Families M}
    (h : S.atLevel k w E) :
    Table S.atoms S.alph G K ⟨S.μ w,E,⟨k,hk⟩⟩ (S.Pval K w) := by
  induction k generalizing w E with
  | zero =>
    apply S.lift_grade proj lo ⟨0,hk⟩ _ h
    intro x F hf
    change initial S.D S.hi S.μ x F at hf
    have ht := hf.2
    rw [upper_atom S.hi S.μ (fun y e => S.simple x hf.1 y (S.refine _ _ e).1)] at ht
    exact .atom ⟨x,hf.1,rfl⟩ ⟨rfl,ht⟩ (S.valid_P _ _) (S.P_atom K hf.1)
  | succ k ih =>
    apply S.lift_grade proj lo ⟨k+1,hk⟩ _ h
    intro x F hf
    have hk' : k < H M + 1 := Nat.lt_of_succ_lt hk
    change S.sources (k+1) x F at hf
    rw [sources] at hf
    rcases hf with ho|⟨hx,E,ho,he,hle⟩
    · exact .relax (ih hk' ho) rfl (show k ≤ k+1 by omega) le_rfl (S.valid_P _ _) Subset.rfl
    let a : Color M := ⟨S.μ x,E,⟨k,hk'⟩⟩
    have hj := S.joint_P proj hi (x := x) (a := a) ⟨rfl,ho⟩ K
    have hm : S.μ x*S.μ x=S.μ x := by rw [← S.mul,hx]
    have hl : timesLower (S.Pval K x) (S.Pval K x) = S.Pval K x := by rw [← S.P_mul,hx]
    have new := Table.upper (ih hk' ho) hm he hl hj hk
    exact .relax new rfl le_rfl hle (S.valid_P _ _) Subset.rfl

theorem complete_table {w : W} {a : Color M} (h : S.colors w a) :
    Table S.atoms S.alph G K a (S.Pval K w) := by
  have k := S.complete_grade proj hi lo a.level.val a.level.isLt h.2
  rw [h.1] at k
  exact k

theorem complete_query [Fintype X] (had : admissible G K) (ex : (S.lo.frame S.colors).Exact G)
    {U : Set M} (hn : U.Nonempty) (pt : Pointlike S.hi S.μ U) :
    certificate S.atoms S.alph G K U := by
  refine ⟨had,?_,hn,?_⟩
  · intro s a ha
    obtain ⟨w,hw,hu⟩ := unfold_state S.lo S.colors G
      (truth_closed S.D S.hi S.μ S.fibers) had.2.2.1 ex ha
    exact ⟨_,S.complete_table proj hi lo hw,had.2.2.2.2.2 s,hu⟩
  obtain ⟨w,hw⟩ := (point_Q hn).mp pt
  have ht := top_truth S.D S.hi S.μ S.mul S.fibers hi w (E := S.Qval w) le_rfl
  exact ⟨_,_,S.complete_table proj hi lo ht,hw⟩

end Setting
end Covering
