module

public import Covering.Observation
public import Covering.Enlargement

@[expose] public section
open Set Filter
namespace Covering
namespace Free

variable {A W B M D Q : Type} [Monoid W] [TopologicalSpace W] [Monoid B]
    [Monoid M] [Monoid D] [PartialOrder D] [Finite D] [Monoid Q] [PartialOrder Q]

omit [Finite D] in
theorem stage_algebra (F : W → B → Prop) (P : W → D) (n) :
    Saturated (fullAlgebra D) (stages (fullAlgebra D) F P n) := by
  cases n <;> rw [stages] <;>
    exact ⟨fun _ _ => closed_all fun _ => closed_all fun ht => closed_all fun _ => ht.closed _ _,
      fun h k T ht f => ht.mul (h T ht f) (k T ht f),
      fun h a b T ht f => ht.down (h T ht f) a b⟩

variable (F : W → B → Prop) (P : W → M) (π : M →* D) (φ : M →* Q)
    (mulQ : ∀ {a b c d : Q}, a ≤ b → c ≤ d → a*c ≤ b*d)

local notation "S" => stages (fullAlgebra D) F (π ∘ P)
local notation "R" => stages (fullAlgebra Q) F (φ ∘ P)

def witness (n : ℕ) (w : W) (b : B) (q : Q) :=
  ∃ s, q ≤ φ s ∧ S n w b (π s)

include mulQ in
theorem witness_sat (n : ℕ) : Saturated (fullAlgebra Q) (witness F P π φ n) := by
  constructor
  · intro b q
    let I := {e : D // ∃ s, q ≤ φ s ∧ π s=e}
    have eq : {x | witness F P π φ n x b q} = ⋃ i : I, {x | S n x b i.val} := by
      ext x
      constructor
      · rintro ⟨s,le,h⟩
        exact mem_iUnion.mpr ⟨⟨_,s,le,rfl⟩,h⟩
      intro h
      obtain ⟨i,m⟩ := mem_iUnion.mp h
      obtain ⟨s,le,e⟩ := i.property
      exact ⟨s,le,e.symm ▸ m⟩
    rw [eq]
    exact isClosed_iUnion_of_finite fun i => (stage_algebra F (π ∘ P) n).closed b i.val
  · rintro x y b c q r ⟨s,h,k⟩ ⟨t,l,m⟩
    refine ⟨s*t,?_,?_⟩
    · rw [map_mul]; exact mulQ h l
    rw [map_mul]
    exact (stage_algebra F (π ∘ P) n).mul k m
  rintro x b i j ⟨s,h,k⟩ _ le
  exact ⟨s,le.trans h,k⟩

include mulQ in
theorem witness_idem {n w b q} (hw : w*w=w) (hb : b*b=b) (hq : q*q=q)
    (h : witness F P π φ n w b q) :
    ∃ s, q ≤ φ s ∧ S n w b (π s) ∧ π s * π s = π s := by
  obtain ⟨s,le,m⟩ := h
  have power (k : ℕ) : q ≤ φ (s^(k+1)) ∧ S n w b (π (s^(k+1))) := by
    induction k with
    | zero => simpa only [Nat.zero_add,pow_one] using And.intro le m
    | succ k ih =>
      rw [pow_succ,map_mul,map_mul]
      have prod := (stage_algebra F (π ∘ P) n).mul ih.2 m
      rw [hw,hb] at prod
      exact ⟨hq ▸ mulQ ih.1 le,prod⟩
  obtain ⟨e,he,ev⟩ := finite_power (π s)
  obtain ⟨k,hk⟩ := ev.exists
  have key : π (s^(k.factorial-1+1))=e := by
    rw [Nat.sub_add_cancel (Nat.factorial_pos _),map_pow,hk]
  exact ⟨_,(power (k.factorial-1)).1,(power _).2,by rw [key,he]⟩

include mulQ in
theorem lift_stage (n : ℕ) {x b q} (h : R n x b q) : witness F P π φ n x b q := by
  induction n generalizing x b q with
  | zero =>
    rw [stages] at h
    apply h _ (witness_sat F P π φ mulQ 0)
    rintro w a i ⟨hw,_,hi⟩
    refine ⟨P w,hi,?_⟩
    rw [stages]
    exact fun _ _ add => add _ _ _ ⟨hw,mem_univ _,le_rfl⟩
  | succ n ih =>
    rw [stages] at h
    apply h _ (witness_sat F P π φ mulQ (n+1))
    rintro w a i (m|⟨hw,ha,j,m,hj,rfl⟩)
    · obtain ⟨s,le,k⟩ := ih m
      exact ⟨s,le,stages_raise k (Nat.le_succ _)⟩
    obtain ⟨s,le,k,idem⟩ := witness_idem F P π φ mulQ hw ha hj (ih m)
    refine ⟨s*P w*s,?_,?_⟩
    · rw [map_mul,map_mul]
      exact mulQ (mulQ le le_rfl) le
    rw [map_mul,map_mul,stages]
    exact fun _ _ add => add _ _ _ (Or.inr ⟨hw,ha,π s,k,idem,rfl⟩)

variable [PartialOrder M] [Finite A] [Finite B] [Finite Q]

theorem width_independent (P : Word A → M) (u : Word A)
    (hm : ∀ x y, P (x*y)=P x*P y)
    (cl : ∀ m, IsClosed {x | m ≤ P x})
    (mul : ∀ {a b c d : M}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (wqo : WellQuasiOrdered ((· ≤ ·) : M → M → Prop)) :
    ∃ H : ℕ, ∀ (B D : Type) [Monoid B] [Finite B] [Monoid D] [PartialOrder D] [Finite D]
      (F : Word A → B → Prop) (_ : ∀ b, IsClosed {w | F w b}) (π : M →* D)
      (_ : Monotone π) (b : B), semihull F u b →
        ∀ n ≥ H, stages (fullAlgebra D) F (π ∘ P) n u b (π (P u)) := by
  let G : Set M := {P u}
  let : Finite (Observation.Carrier G) := Observation.finite_goals mul wqo (finite_singleton _)
  let ψ := Observation.hom G
  let H := heightJ (univ : Set (Observation.Carrier G))
  refine ⟨H,?_⟩
  intro B D _ _ _ _ _ F hc π mono b h n hn
  have aux : stages (fullAlgebra (Observation.Carrier G)) F (ψ ∘ P) H u b (ψ (P u)) :=
    (finite_enlargement F (ψ ∘ P) hc (Observation.closed_upper mul wqo P cl)
      (fun x y => by simp only [Function.comp_apply,hm,map_mul])
      (fun p q => Observation.ordered p q)).2 u b ((hull_products F u b).mp h)
  obtain ⟨s,le,k⟩ := lift_stage F P π ψ (fun p q => Observation.ordered p q) H aux
  have d : P u ≤ s := Observation.reflects (mem_singleton _) le
  exact stages_raise ((stage_algebra F (π ∘ P) H).down k (mem_univ _) (mono d)) hn

end Free
end Covering
