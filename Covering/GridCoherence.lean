module

public import Covering.GridTruth

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Scene

variable {A : Type} {S T : Sorts}

def related (f : Link S T) (U : Truth A S) (V : Truth A T) :=
  ∀ g x a, U.F g x a ↔ ∃ b, V.F (f.grade g) x b ∧ a ≤ f.project b

namespace Link
variable {f : Link S T} {U : Truth A S} {V : Truth A T}

theorem hull (r : related f U V) (g x a) :
    generated (U.F g) x a ↔ ∃ b, generated (V.F (f.grade g)) x b ∧ a ≤ f.project b := by
  let G := V.F (f.grade g)
  let J (w : Word A) (c : S.B) := ∃ b, generated G w b ∧ c ≤ f.project b
  constructor
  · intro h
    have closed : ClosedTable J := by
      constructor
      · intro c
        apply finite_closed_exists
        intro b
        by_cases e : c ≤ f.project b
        · simp only [e,and_true]
          exact (generated_table _).closed b
        simp [e]
      · rintro u v c d ⟨i,hi,p⟩ ⟨j,hj,q⟩
        exact ⟨i*j,(generated_table _).mul hi hj,by rw [map_mul]; exact S.mono p q⟩
      rintro u c d ⟨b,hb,k⟩ l
      exact ⟨b,hb,l.trans k⟩
    apply h J closed
    intro y c k
    obtain ⟨b,hb,m⟩ := (r g y c).mp k
    exact ⟨b,gen_base hb,m⟩
  rintro ⟨b,hb,k⟩
  apply (generated_table _).down _ k
  have h : ClosedTable (fun y c => generated (U.F g) y (f.project c)) := by
    refine ⟨fun _ => (generated_table _).closed _,?_,
      fun p q => (generated_table _).down p (f.mono q)⟩
    intro y z c d hy hz
    rw [map_mul]
    exact (generated_table _).mul hy hz
  exact hb _ h fun y c hc => gen_base ((r g y _).mpr ⟨c,hc,le_rfl⟩)

theorem truth_lift (r : related f U V) (x a) :
    U.holds x a ↔ V.holds x (f.liftCol a) := by
  unfold Truth.holds
  rw [hull r]
  constructor
  · rintro ⟨b,h,k⟩
    exact (generated_table _).down h ((f.adj _ _).mpr k)
  intro h
  exact ⟨_,h,(f.inv _).ge⟩

variable (R : Comparison (Word A)) {K L : ℕ}

theorem profile (r : related f U V) (kl : K ≤ L) (x) :
    U.profile R K x = f.homD kl (V.profile R L x) := by
  change (U.above R x).read K = f.small K ((V.above R x).read L)
  rw [f.restrict_scene kl]
  apply le_antisymm
  · exact sim _ _ _ id (fun _ h => h) (fun h => h)
      (fun ⟨z,h,k⟩ => ⟨z,h,(truth_lift r z _).mp k⟩)
  exact sim _ _ _ id (fun _ h => h) (fun h => h)
    (fun ⟨z,h,k⟩ => ⟨z,h,(truth_lift r z _).mpr k⟩)

theorem stages_image (r : related f U V) (kl : K ≤ L) (g n x a d) :
    bothStages (U.F g) (U.profile R K) n x a d ↔
    imageAt (V.F (f.grade g)) (V.profile R L) f.project (f.homD kl) n x a d := by
  rw [show U.profile R K = (f.homD kl) ∘ (V.profile R L) from funext (profile R r kl)]
  apply coherent _ _ _ _ S.mono product_mono _ (r g) f.mono
  intro b c h t m
  exact (f.small_iff kl c t).mpr (let k := (f.small_iff kl b t).mp m; ⟨k.1,h k.2⟩)

theorem generator_image (r : related f U V) (kl : K ≤ L) (g n x) (z : S.B × D S K) :
    seeds (U.F g) (U.profile R K) n x z ↔
    ∃ w, seeds (V.F (f.grade g)) (V.profile R L) n x w ∧
      z.1 ≤ f.project w.1 ∧ z.2 ≤ f.homD kl w.2 := by
  have mono : Monotone (f.homD kl) := by
    intro b c h t m
    exact (f.small_iff kl c t).mpr (let k := (f.small_iff kl b t).mp m; ⟨k.1,h k.2⟩)
  cases n with
  | zero =>
    simp only [seeds_zero (U.F g) _ (fun h k => U.down g h k),seeds_zero (V.F (f.grade g)) _ (fun h k => V.down _ h k),profile R r kl]
    constructor
    · rintro ⟨a,k⟩
      obtain ⟨b,hb,m⟩ := (r _ _ _).mp a
      exact ⟨(b,V.profile R L x),⟨hb,le_rfl⟩,m,k⟩
    rintro ⟨w,⟨hb,k⟩,m,l⟩
    exact ⟨(r _ _ _).mpr ⟨_,hb,m⟩,l.trans (mono k)⟩
  | succ n =>
    simp only [seeds_succ]
    constructor
    · rintro (m|⟨hx,b,e,h,hb,he,i,j⟩)
      · obtain ⟨a,d,k,l⟩ := (stages_image R r kl _ _ _ _ _).mp m
        exact ⟨(a,d),.inl k,l⟩
      have p := (stages_image R r kl _ _ _ _ _).mp h
      obtain ⟨a,d,k,l,s,ha,hd⟩ := lift_idempotent _ _ _ _ S.mono product_mono _ p hx hb he
      refine ⟨(a,d*V.profile R L x*d),.inr ⟨hx,a,d,k,ha,hd,le_rfl,le_rfl⟩,
        i.trans l,j.trans ?_⟩
      change e*U.profile R K x*e ≤ f.homD kl (d*V.profile R L x*d)
      rw [map_mul,map_mul,profile R r kl]
      exact product_mono (product_mono s le_rfl) s
    rintro ⟨w,m|⟨hx,b,e,k,hb,he,u,v⟩,i,j⟩
    · exact .inl ((stages_image R r kl _ _ _ _ _).mpr ⟨_,_,m,i,j⟩)
    refine .inr ⟨hx,f.project b,f.homD kl e,(stages_image R r kl _ _ _ _ _).mpr
      ⟨b,e,k,le_rfl,le_rfl⟩,by rw [← map_mul,hb],by rw [← map_mul,he],
      i.trans (f.mono u),j.trans ((mono v).trans_eq ?_)⟩
    rw [map_mul,map_mul,profile R r kl]

theorem step_related [Finite A] (law : ProductLaws R) (r : related f U V)
    {g h : ℕ} (kl : K ≤ L) (gh : g ≤ h) :
    related (f.extend kl gh) (U.step R law K g) (V.step R law L h) :=
  fun a x z => generator_image R r kl a.1 a.2.val x z

end Link
end Grid
end Covering
