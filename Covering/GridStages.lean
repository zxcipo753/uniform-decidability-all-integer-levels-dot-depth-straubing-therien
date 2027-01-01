module

public import Covering.GridMaps

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free

variable {A B E : Type} [Monoid B] [PartialOrder B] [Monoid E] [PartialOrder E]

/-- Include decreases already among the generators. -/
def seeds (F : Word A → B → Prop) (P : Word A → E) (n : ℕ) (x : Word A) (a : B × E) :=
  ∃ b, generators F P n x b ∧ a ≤ b

variable (F : Word A → B → Prop) (P : Word A → E)

theorem seeds_hull (n) (x) (a : B × E) :
    generated (seeds F P n) x a ↔ bothStages F P n x a.1 a.2 := by
  rw [← generated_slice]
  constructor
  · intro h
    apply h _ (generated_table _)
    rintro _ _ ⟨_,k,m⟩
    exact (generated_table _).down (gen_base k) m
  intro h
  exact h _ (generated_table _) fun _ b k => gen_base ⟨b,k,le_rfl⟩

theorem down_cuts (G : Word A → B → Prop) (cut : cutData G) :
    cutData (fun x a => ∃ b, G x b ∧ a ≤ b) := by
  have promote {x a} (h : splits G x a) :
      splits (fun y c => ∃ b, G y b ∧ c ≤ b) x a := by
    intro y z e
    obtain ⟨b,c,hb,hc,k⟩ := h y z e
    exact ⟨b,c,⟨b,hb,le_rfl⟩,⟨c,hc,le_rfl⟩,k⟩
  rintro x a ⟨b,h,k⟩
  rcases cut x b h with s|⟨p,i,j,m,n,t,u,v⟩
  · exact .inl (split_down (promote s) k)
  exact .inr ⟨p,i,j,k.trans m,⟨j,n,le_rfl⟩,promote t,u,v⟩

theorem seeds_zero (down : ∀ {x a b}, F x b → a ≤ b → F x a) (x) (z : B × E) :
    seeds F P 0 x z ↔ F x z.1 ∧ z.2 ≤ P x := by
  simp only [seeds,generators]
  exact ⟨fun ⟨_,⟨h,k⟩,e,m⟩ => ⟨down h e,m.trans k⟩,fun h => ⟨z,h,le_rfl⟩⟩

theorem seeds_succ (n x) (z : B × E) : seeds F P (n+1) x z ↔
    bothStages F P n x z.1 z.2 ∨
    (x*x=x ∧ ∃ b e, bothStages F P n x b e ∧ b*b=b ∧ e*e=e ∧ z.1 ≤ b ∧ z.2 ≤ e*P x*e) := by
  simp only [seeds,generators]
  constructor
  · rintro ⟨⟨b,d⟩,h|⟨hx,hb,e,m,he,k⟩,l,g⟩
    · exact .inl (both_down F P n h l g)
    exact .inr ⟨hx,b,e,m,hb,he,l,g.trans_eq k⟩
  rintro (h|⟨hx,b,e,m,hb,he,l,g⟩)
  · exact ⟨z,.inl h,le_rfl⟩
  exact ⟨(b,e*P x*e),.inr ⟨hx,hb,e,m,he,rfl⟩,l,g⟩

theorem seeds_closed [Finite B] [Finite E]
    (down : ∀ {x a b}, F x b → a ≤ b → F x a)
    (cl : ∀ b, IsClosed {x | F x b}) (cp : ∀ e, IsClosed {x | e ≤ P x})
    (me : ∀ {a b c d : E}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (n) (z : B × E) : IsClosed {x | seeds F P n x z} := by
  cases n with
  | zero =>
    simp only [seeds_zero F P down]
    exact (cl _).inter (cp _)
  | succ n =>
    have eq (e : E) (x) : z.2 ≤ e*P x*e ↔ ∃ q, q ≤ P x ∧ z.2 ≤ e*q*e :=
      ⟨fun h => ⟨_,le_rfl,h⟩,fun ⟨_,h,k⟩ => k.trans (me (me le_rfl h) le_rfl)⟩
    simp only [seeds_succ,eq]
    apply IsClosed.union ((both_table F P n).closed z)
    apply IsClosed.inter (isClosed_eq (continuous_id.mul continuous_id) continuous_id)
    apply finite_closed_exists
    intro b
    apply finite_closed_exists
    intro e
    apply IsClosed.inter ((both_table F P n).closed (b,e))
    by_cases h : b*b=b ∧ e*e=e ∧ z.1 ≤ b
    · simp only [h.1,h.2.1,h.2.2,true_and]
      apply finite_closed_exists
      intro q
      by_cases g : z.2 ≤ e*q*e
      · simp only [g,and_true]; exact cp q
      simp [g]
    simp only [← and_assoc,h,false_and]
    exact isClosed_empty

theorem inside (cl : ∀ e, IsClosed {x | e ≤ P x}) (hm : ∀ x y, P (x*y)=P x*P y)
    (me : ∀ {a b c d : E}, a ≤ b → c ≤ d → a*c ≤ b*d)
    {n x b d} (h : bothStages F P n x b d) : generated F x b ∧ d ≤ P x := by
  let T (w : Word A) (i : B) (j : E) := generated F w i ∧ j ≤ P w
  have t : Saturated (fullAlgebra E) T := by
    refine ⟨fun a e => ((generated_table F).closed a).inter (cl e),?_,
      fun p _ k => ⟨p.1,k.trans p.2⟩⟩
    intro u v i j a c p q
    exact ⟨(generated_table F).mul p.1 q.1,(me p.2 q.2).trans_eq (hm _ _).symm⟩
  have down (u a c e) (m : T u a e) (k : c ≤ a) : T u c e :=
    ⟨(generated_table F).down m.1 k,m.2⟩
  induction n generalizing x b d with
  | zero =>
    simp only [bothStages_zero] at h
    exact h _ t down fun _ _ _ m => ⟨gen_base m.1,m.2⟩
  | succ n ih =>
    simp only [bothStages_succ] at h
    apply h _ t down
    rintro p i j (m|⟨hp,_,e,m,_,rfl⟩)
    · exact ih m
    obtain ⟨a,k⟩ := ih m
    have eq : P p*P p=P p := by rw [← hm,hp]
    exact ⟨a,(me (me k le_rfl) k).trans_eq (by rw [eq,eq])⟩

end Grid
end Covering
