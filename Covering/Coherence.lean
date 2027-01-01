module

public import Covering.UniformBound

@[expose] public section
open Set Filter
namespace Covering
namespace Free

variable {A B D C E : Type} [Monoid B] [PartialOrder B] [Monoid D] [PartialOrder D]
    [Monoid C] [PartialOrder C] [Monoid E] [PartialOrder E]

variable (F : Word A → B → Prop) (P : Word A → D)

theorem both_table (n) :
    ClosedTable (fun x (z : B × D) => bothStages F P n x z.1 z.2) := by
  have hull (G : Word A → B → D → Prop) :
      ClosedTable (fun x (z : B × D) => bothHull G x z.1 z.2) := by
    constructor
    · exact fun _ => closed_all fun _ => closed_all fun h => closed_all fun _ =>
        closed_all fun _ => h.closed _ _
    · exact fun h k T t d a => t.mul (h T t d a) (k T t d a)
    exact fun h k T t d a => d _ _ _ _ (t.down (h T t d a) (mem_univ _) k.2) k.1
  cases n <;> simp only [bothStages_zero,bothStages_succ] <;> exact hull _

theorem both_down (n) {x b d c e} (h : bothStages F P n x b d) (k : c ≤ b) (m : e ≤ d) :
    bothStages F P n x c e :=
  (both_table F P n).down (a := (b,d)) (b := (c,e)) h ⟨k,m⟩

theorem both_mul (n) {x y b d c e} (h : bothStages F P n x b d) (k : bothStages F P n y c e) :
    bothStages F P n (x*y) (b*c) (d*e) :=
  (both_table F P n).mul (a := (b,d)) (b := (c,e)) h k

theorem both_promote (n) {x b d} (h : bothStages F P n x b d) :
    bothStages F P (n+1) x b d := by
  simp only [bothStages_succ]
  exact fun _ _ _ a => a _ _ _ (.inl h)

theorem both_enrich (n) {x b d} (h : bothStages F P n x b d)
    (hx : x*x=x) (hb : b*b=b) (hd : d*d=d) : bothStages F P (n+1) x b (d*P x*d) := by
  simp only [bothStages_succ]
  exact fun _ _ _ a => a _ _ _ (.inr ⟨hx,hb,d,h,hd,rfl⟩)

def imageAt (π : B →* C) (ρ : D →* E) (n : ℕ) (x : Word A) (c : C) (e : E) :=
  ∃ b d, bothStages F P n x b d ∧ c ≤ π b ∧ e ≤ ρ d

variable (π : B →* C) (ρ : D →* E)
    (mc : ∀ {a b c d : C}, a ≤ b → c ≤ d → a*c ≤ b*d)
    (me : ∀ {a b c d : E}, a ≤ b → c ≤ d → a*c ≤ b*d)

include mc me in
theorem image_mul (n) {x y c e g k} (h : imageAt F P π ρ n x c e)
    (l : imageAt F P π ρ n y g k) : imageAt F P π ρ n (x*y) (c*g) (e*k) := by
  obtain ⟨a,b,ha,hb,hc⟩ := h
  obtain ⟨u,v,hu,hv,hw⟩ := l
  exact ⟨_,_,both_mul F P n ha hu,by rw [map_mul]; exact mc hb hv,by rw [map_mul]; exact me hc hw⟩

variable [Finite B] [Finite D]

include mc me in
theorem image_closed (n) : Saturated (fullAlgebra E) (imageAt F P π ρ n) := by
  refine ⟨?_,fun h k => image_mul F P π ρ mc me n h k,?_⟩
  · intro c e
    let I := {z : B × D // c ≤ π z.1 ∧ e ≤ ρ z.2}
    have eq : {x | imageAt F P π ρ n x c e} =
        ⋃ z : I, {x | bothStages F P n x z.val.1 z.val.2} := by
      ext x
      constructor
      · rintro ⟨a,b,h,k⟩
        exact mem_iUnion.mpr ⟨⟨(a,b),k⟩,h⟩
      intro h
      obtain ⟨z,m⟩ := mem_iUnion.mp h
      exact ⟨_,_,m,z.property⟩
    rw [eq]
    exact isClosed_iUnion_of_finite fun z => (both_table F P n).closed z.val
  rintro _ _ _ _ ⟨a,b,h,k,g⟩ _ l
  exact ⟨a,b,h,k,l.trans g⟩

include mc me in
theorem lift_idempotent (n) {x c e} (h : imageAt F P π ρ n x c e)
    (hx : x*x=x) (hc : c*c=c) (he : e*e=e) :
    ∃ a b, bothStages F P n x a b ∧ c ≤ π a ∧ e ≤ ρ b ∧ a*a=a ∧ b*b=b := by
  obtain ⟨a,b,h,ca,eb⟩ := h
  let z := (a,b)
  have power (k : ℕ) : bothStages F P n x (z^(k+1)).1 (z^(k+1)).2 ∧
      c ≤ π (z^(k+1)).1 ∧ e ≤ ρ (z^(k+1)).2 := by
    induction k with
    | zero => simpa only [Nat.zero_add,pow_one,z] using And.intro h (And.intro ca eb)
    | succ k ih =>
      rw [pow_succ,Prod.fst_mul,Prod.snd_mul,map_mul,map_mul]
      exact ⟨hx ▸ both_mul F P n ih.1 h,hc ▸ mc ih.2.1 ca,he ▸ me ih.2.2 eb⟩
  obtain ⟨u,idem,ev⟩ := finite_power z
  obtain ⟨k,hk⟩ := ev.exists
  have aux := power (k.factorial-1)
  rw [Nat.sub_add_cancel (Nat.factorial_pos _),hk] at aux
  exact ⟨_,_,aux.1,aux.2.1,aux.2.2,congrArg Prod.fst idem,congrArg Prod.snd idem⟩

variable (G : Word A → C → Prop)
    (gen : ∀ x c, G x c ↔ ∃ b, F x b ∧ c ≤ π b)

include gen mc me in
theorem lift_restriction (n) {x c e} (h : bothStages G (ρ ∘ P) n x c e) :
    imageAt F P π ρ n x c e := by
  have down (j x i k d) (h : imageAt F P π ρ j x i d) (le : k ≤ i) :
      imageAt F P π ρ j x k d := by
    obtain ⟨b,a,m,g,l⟩ := h
    exact ⟨b,a,m,le.trans g,l⟩
  induction n generalizing x c e with
  | zero =>
    simp only [bothStages_zero] at h
    apply h _ (image_closed F P π ρ mc me 0) (down _)
    rintro x c e ⟨m,l⟩
    obtain ⟨b,hb,k⟩ := (gen x c).mp m
    refine ⟨b,P x,?_,k,l⟩
    simp only [bothStages_zero]
    exact fun _ _ _ add => add _ _ _ ⟨hb,le_rfl⟩
  | succ n ih =>
    simp only [bothStages_succ] at h
    apply h _ (image_closed F P π ρ mc me (n+1)) (down _)
    rintro x i d (m|⟨hx,hi,f,m,hf,rfl⟩)
    · obtain ⟨a,b,k,g,l⟩ := ih m
      exact ⟨_,_,both_promote F P _ k,g,l⟩
    obtain ⟨a,b,k,g,l,ha,hb⟩ := lift_idempotent F P π ρ mc me n (ih m) hx hi hf
    exact ⟨_,_,both_enrich F P n k hx ha hb,g,by
      rw [map_mul,map_mul]; exact me (me l le_rfl) l⟩

include gen mc me in
theorem coherent (mp : Monotone π) (mr : Monotone ρ) (n) (x c e) :
    bothStages G (ρ ∘ P) n x c e ↔ imageAt F P π ρ n x c e := by
  refine ⟨lift_restriction F P π ρ mc me G gen n,?_⟩
  rintro ⟨b,d,h,le,k⟩
  apply both_down G (ρ ∘ P) n _ le k
  have pre (T : Word A → C → E → Prop) (ht : Saturated (fullAlgebra E) T) :
      Saturated (fullAlgebra D) (fun x a j => T x (π a) (ρ j)) := by
    refine ⟨fun _ _ => ht.closed _ _,?_,fun m _ l => ht.down m (mem_univ _) (mr l)⟩
    intro u v i j a b hu hv
    change T _ (π _) (ρ (a*b))
    rw [map_mul,map_mul]
    exact ht.mul hu hv
  clear le k
  induction n generalizing x b d with
  | zero =>
    simp only [bothStages_zero] at h ⊢
    intro T ht down add
    apply h _ (pre T ht) (fun _ _ _ _ m g => down _ _ _ _ m (mp g))
    rintro u a j ⟨m,l⟩
    exact add _ _ _ ⟨(gen _ _).mpr ⟨_,m,le_rfl⟩,mr l⟩
  | succ n ih =>
    simp only [bothStages_succ] at h ⊢
    intro T ht down add
    apply h _ (pre T ht) (fun _ _ _ _ m g => down _ _ _ _ m (mp g))
    rintro u a j (m|⟨hu,ha,i,m,hi,rfl⟩)
    · exact add _ _ _ (.inl (ih _ _ _ m))
    exact add _ _ _ (.inr ⟨hu,by rw [← map_mul,ha],ρ i,ih _ _ _ m,by rw [← map_mul,hi],
      by rw [map_mul,map_mul]; rfl⟩)

end Free
end Covering
