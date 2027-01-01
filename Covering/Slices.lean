module

public import Covering.Caps

@[expose] public section
open Set
namespace Covering
namespace Free

variable {A B D : Type} [Monoid B] [PartialOrder B] [Monoid D] [PartialOrder D]

/-- The second disjunct records the absorption identities at an inserted
generator. This condition survives attachment of any lower zero grades. -/
def cutData (F : Word A → B → Prop) :=
  ∀ w f, F w f → splits F w f ∨
    (w*w=w ∧ ∃ a g, f ≤ g ∧ F w g ∧ splits F w a ∧ a*g=g ∧ g*a=g)

theorem atomic_cuts [Finite A] (μ : Word A → B) (hm : ∀ x y, μ (x*y)=μ x*μ y) :
    cutData (atomGraph (words A) μ) := by
  rintro _ _ ⟨⟨l,rfl,sz⟩,rfl⟩
  left
  intro x y h
  obtain ⟨p,q,e,rfl,rfl⟩ := (words A).finite_cut h.symm
  subst l
  rw [List.length_append] at sz
  exact ⟨_,_,⟨⟨p,rfl,by omega⟩,rfl⟩,⟨⟨q,rfl,by omega⟩,rfl⟩,le_of_eq (by
    rw [← hm,h])⟩

theorem generated_cuts [Finite A] [Finite B] (F : Word A → B → Prop)
    (mb : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (base : cutData F) {w b} (h : generated F w b) : splits (generated F) w b := by
  refine split_generated mb cuts.2.1 open_mul F ?_ h
  intro p f hf x y e
  rcases base p f hf with split|⟨hp,a,g,fg,hg,k,ag,ga⟩
  · obtain ⟨i,j,hi,hj,l⟩ := split x y e
    exact ⟨i,j,gen_base hi,gen_base hj,l⟩
  obtain ⟨i,j,hi,hj,l⟩ := k x y e
  have t := generated_table F
  obtain ⟨z,⟨_,hy⟩|⟨hx,_⟩⟩ := cuts.2.1 (hp.trans e)
  · have yy : y*p=y := by rw [hy,mul_assoc,hp]
    refine ⟨i,j*g,gen_base hi,yy ▸ t.mul (gen_base hj) (gen_base hg),?_⟩
    rw [← mul_assoc]
    exact fg.trans ((le_of_eq ag.symm).trans (mb l le_rfl))
  have xx : p*x=x := by rw [hx,← mul_assoc,hp]
  refine ⟨g*i,j,xx ▸ t.mul (gen_base hg) (gen_base hi),gen_base hj,?_⟩
  rw [mul_assoc]
  exact fg.trans ((le_of_eq ga.symm).trans (mb le_rfl l))

variable (F : Word A → B → Prop) (P : Word A → D)

def generators : ℕ → Word A → B × D → Prop
  | 0 => fun w z => F w z.1 ∧ z.2 ≤ P w
  | n+1 => fun w z => bothStages F P n w z.1 z.2 ∨
      (w*w=w ∧ z.1*z.1=z.1 ∧ ∃ e, bothStages F P n w z.1 e ∧ e*e=e ∧ z.2=e*P w*e)

theorem generated_slice (n) (w) (z : B × D) :
    generated (generators F P n) w z ↔ bothStages F P n w z.1 z.2 := by
  constructor
  · intro h
    apply h _ (both_table F P n)
    intro x a k
    cases n <;> simp only [bothStages_zero,bothStages_succ] <;> exact fun _ _ _ add => add _ _ _ k
  intro h
  let T := generated (generators F P n)
  have t : ClosedTable T := generated_table _
  have sat : Saturated (fullAlgebra D) (fun x i j => T x (i,j)) := by
    refine ⟨fun _ _ => t.closed _,?_,?_⟩
    · intro x y a b i j p q
      exact t.mul p q
    exact fun p _ q => t.down p ⟨le_rfl,q⟩
  have k (x a b d) (m : T x (a,d)) (e : b ≤ a) : T x (b,d) := t.down m ⟨e,le_rfl⟩
  cases n <;> simp only [bothStages_zero,bothStages_succ] at h <;>
    exact h _ sat k fun _ _ _ m => gen_base (F := generators F P _) m

theorem zero_cuts (hm : ∀ x y, P (x*y)=P x*P y) (base : cutData F) :
    cutData (generators F P 0) := by
  have lift (w a d) (le : d ≤ P w) (e : splits F w a) :
      splits (generators F P 0) w (a,d) := by
    intro x y h
    obtain ⟨i,j,hi,hj,m⟩ := e x y h
    rw [h,hm] at le
    exact ⟨(i,P x),(j,P y),⟨hi,le_rfl⟩,⟨hj,le_rfl⟩,m,le⟩
  rintro w ⟨b,d⟩ h
  rw [generators] at h
  rcases base w b h.1 with k|⟨hw,a,g,bg,hg,s,m,l⟩
  · exact .inl (lift w b d h.2 k)
  have e : P w*P w=P w := by rw [← hm,hw]
  exact .inr ⟨hw,(a,P w),(g,P w),⟨bg,h.2⟩,⟨hg,le_rfl⟩,lift _ _ _ le_rfl s,
    Prod.ext m e,Prod.ext l e⟩

variable [Finite A] [Finite B] [Finite D]
    (mb : ∀ {a b c d : B}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (md : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (hm : ∀ x y, P (x*y)=P x*P y) (base : cutData F)

include mb md hm base

theorem slice_cuts (n) : cutData (generators F P n) := by
  induction n with
  | zero => exact zero_cuts F P hm base
  | succ n ih =>
    have lift (w b d) (h : bothStages F P n w b d) :
        splits (generators F P (n+1)) w (b,d) := by
      have k := generated_cuts (B := B × D) (generators F P n)
        (fun {a b c d} p q => And.intro (mb p.1 q.1) (md p.2 q.2)) ih ((generated_slice F P n w (b,d)).mpr h)
      intro x y e
      obtain ⟨i,j,hi,hj,m⟩ := k x y e
      rw [generators]
      exact ⟨i,j,.inl ((generated_slice F P n x i).mp hi),.inl ((generated_slice F P n y j).mp hj),m⟩
    rintro w ⟨b,d⟩ h
    simp only [generators] at h
    rcases h with h|⟨hw,hb,e,k,he,rfl⟩
    · exact .inl (lift w b d h)
    refine .inr ⟨hw,(b,e),(b,e*P w*e),le_rfl,?_,lift w b e k,Prod.ext hb ?_,Prod.ext hb ?_⟩
    · rw [generators]
      exact .inr ⟨hw,hb,e,k,he,rfl⟩
    · change e*(e*P w*e)=e*P w*e
      rw [← mul_assoc,← mul_assoc,he]
    change e*P w*e*e=e*P w*e
    rw [mul_assoc,he]

theorem split_slice (n) {x y b d} (h : bothStages F P n (x*y) b d) :
    ∃ i j k l, bothStages F P n x i k ∧ bothStages F P n y j l ∧ b ≤ i*j ∧ d ≤ k*l := by
  obtain ⟨u,v,hu,hv,m⟩ := generated_cuts (B := B × D) (generators F P n)
    (fun {a b c d} p q => And.intro (mb p.1 q.1) (md p.2 q.2)) (slice_cuts F P mb md hm base n)
    ((generated_slice F P n _ (b,d)).mpr h) x y rfl
  exact ⟨_,_,_,_,(generated_slice F P n x u).mp hu,(generated_slice F P n y v).mp hv,m⟩

end Free
end Covering
