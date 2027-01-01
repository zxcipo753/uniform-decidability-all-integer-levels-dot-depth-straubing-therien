module

public import Covering.Cuts
public import Covering.Families
public import Covering.Templates

@[expose] public section
open Set
namespace Covering
variable {W D : Type} [Monoid W] [TopologicalSpace W] [Monoid D] [PartialOrder D]

structure ClosedTable (T : W → D → Prop) : Prop where
  closed : ∀ d, IsClosed {w | T w d}
  mul : ∀ {x y a b}, T x a → T y b → T (x*y) (a*b)
  down : ∀ {x a b}, T x a → b ≤ a → T x b

def generated (F : W → D → Prop) (x : W) (d : D) : Prop :=
  ∀ T : W → D → Prop, ClosedTable T → (∀ w a, F w a → T w a) → T x d

theorem generated_table (F : W → D → Prop) : ClosedTable (generated F) where
  closed d := closed_all fun _ => closed_all fun ht => closed_all fun _ => ht.closed d
  mul hx hy := fun T ht h => ht.mul (hx T ht h) (hy T ht h)
  down hx hk := fun T ht h => ht.down (hx T ht h) hk

theorem gen_base {F : W → D → Prop} {x : W} {d : D} (h : F x d) : generated F x d :=
  fun _ _ hf => hf x d h

def possible (T : W → D → Prop) (x y : W) (a : D) :=
  ∃ b c, T x b ∧ T y c ∧ a ≤ b*c

def splits (T : W → D → Prop) (w : W) (d : D) :=
  ∀ x y, w=x*y → possible T x y d

variable (mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d)
variable {T : W → D → Prop}

omit [TopologicalSpace W] in
theorem split_down {x : W} {a b : D} (h : splits T x a) (k : b ≤ a) : splits T x b := by
  intro i j e
  obtain ⟨r,s,hr,hs,hl⟩ := h i j e
  exact ⟨r,s,hr,hs,k.trans hl⟩

include mono in
theorem split_mul (eqd : Equidivisible W) (ht : ClosedTable T)
    {u v : W} {a b : D} (ha : T u a) (hb : T v b)
    (hs : splits T u a) (hk : splits T v b) : splits T (u*v) (a*b) := by
  intro x y e
  obtain ⟨z,⟨h,k⟩|⟨h,k⟩⟩ := eqd e
  · obtain ⟨i,j,hi,hj,hl⟩ := hs x z h
    exact ⟨i,j*b,hi,k.symm ▸ ht.mul hj hb,by rw [← mul_assoc]; exact mono hl le_rfl⟩
  obtain ⟨i,j,hi,hj,hl⟩ := hk z y k
  exact ⟨a*i,j,h.symm ▸ ht.mul ha hi,hj,by rw [mul_assoc]; exact mono le_rfl hl⟩

theorem split_closed [Finite D] (hop : IsOpenMap (fun p : W × W => p.1*p.2))
    (ht : ClosedTable T) (a : D) : IsClosed {w | splits T w a} := by
  let U := {p : W × W | possible T p.1 p.2 a}
  let I := {p : D × D // a ≤ p.1 * p.2}
  have hc : IsClosed U := by
    have eq : U = ⋃ i : I, {w | T w i.val.1} ×ˢ {w | T w i.val.2} := by
      ext p
      constructor
      · rintro ⟨b,c,hb,hc,h⟩
        exact mem_iUnion.mpr ⟨⟨(b,c),h⟩,hb,hc⟩
      intro h
      obtain ⟨i,hi,hj⟩ := mem_iUnion.mp h
      exact ⟨_,_,hi,hj,i.property⟩
    rw [eq]
    exact isClosed_iUnion_of_finite fun i => (ht.closed _).prod (ht.closed _)
  rw [← isOpen_compl_iff]
  have eq : {w | splits T w a}ᶜ = (fun p : W × W => p.1*p.2) '' Uᶜ := by
    ext w
    constructor
    · intro h
      by_contra he
      exact h fun x y e => by
        by_contra k
        exact he ⟨(x,y),k,e.symm⟩
    rintro ⟨⟨x,y⟩,h,rfl⟩ k
    exact h (k x y rfl)
  rw [eq]
  exact hop _ hc.isOpen_compl

include mono in
theorem split_generated [Finite D] (eqd : Equidivisible W)
    (hop : IsOpenMap (fun p : W × W => p.1*p.2)) (F : W → D → Prop)
    (base : ∀ w a, F w a → splits (generated F) w a) {w : W} {d : D}
    (h : generated F w d) : splits (generated F) w d := by
  have ht := generated_table F
  refine (h (fun x b => generated F x b ∧ splits (generated F) x b)
    ⟨fun a => (ht.closed a).inter (split_closed hop ht a),?_,?_⟩
    (fun x a ha => ⟨gen_base ha,base x a ha⟩)).2
  · exact fun h k => ⟨ht.mul h.1 k.1,split_mul mono eqd ht h.1 k.1 h.2 k.2⟩
  exact fun h k => ⟨ht.down h.1 k,split_down h.2 k⟩

def enrich (Q : W → D) (T : W → D → Prop) (w : W) (d : D) :=
  T w d ∨ (w*w=w ∧ ∃ a, T w a ∧ a*a=a ∧ d=a*Q w*a)

def grade (F : W → D → Prop) (Q : W → D) : ℕ → W → D → Prop
  | 0 => generated F
  | n+1 => generated (enrich Q (grade F Q n))

variable (F : W → D → Prop) (Q : W → D)

theorem grade_table (n : ℕ) : ClosedTable (grade F Q n) := by
  cases n <;> rw [grade] <;> exact generated_table _

theorem promote (n : ℕ) {w : W} {a : D} (h : grade F Q n w a) : grade F Q (n+1) w a := by
  rw [grade]
  exact gen_base (Or.inl h)

include mono in
theorem grade_bound (hm : ∀ x y, Q (x*y) = Q x * Q y)
    (hc : ∀ d, IsClosed {w | d ≤ Q w}) (hf : ∀ w a, F w a → a ≤ Q w)
    (n : ℕ) {w : W} {a : D} (h : grade F Q n w a) : a ≤ Q w := by
  have ht : ClosedTable (fun x d => d ≤ Q x) := by
    refine ⟨hc,?_,fun hu hv => hv.trans hu⟩
    intro x y i j hi hj
    rw [hm]
    exact mono hi hj
  induction n generalizing w a with
  | zero => rw [grade] at h; exact h _ ht hf
  | succ n ih =>
    rw [grade] at h
    apply h _ ht
    rintro p d (hp|⟨e,i,hi,_,rfl⟩)
    · exact ih hp
    have eq : Q p * Q p = Q p := by rw [← hm,e]
    have b := ih hi
    exact (mono (mono b (le_refl (Q p))) b).trans (by rw [eq,eq])

include mono in
theorem grade_split [Finite D] (eqd : Equidivisible W)
    (hop : IsOpenMap (fun p : W × W => p.1*p.2))
    (base : ∀ w a, F w a → splits (generated F) w a)
    (n : ℕ) {w : W} {d : D} (h : grade F Q n w d) : splits (grade F Q n) w d := by
  induction n generalizing w d with
  | zero =>
    rw [grade] at h ⊢
    exact split_generated mono eqd hop F base h
  | succ n ih =>
    rw [grade] at h ⊢
    refine split_generated mono eqd hop _ ?_ h
    intro p g hg
    change splits (grade F Q (n+1)) p g
    have lift (a) (ha : grade F Q n p a) : splits (grade F Q (n+1)) p a := by
      intro x y e
      obtain ⟨b,c,hb,hc,hl⟩ := ih ha x y e
      exact ⟨b,c,promote F Q n hb,promote F Q n hc,hl⟩
    rcases hg with hp|⟨e,a,ha,ia,rfl⟩
    · exact lift _ hp
    let b := a*Q p*a
    have hb : grade F Q (n+1) p b := gen_base (F := enrich Q (grade F Q n))
      (Or.inr ⟨e,a,ha,ia,rfl⟩)
    intro x y k
    obtain ⟨u,v,hu,hv,hl⟩ := lift _ ha x y k
    have table := grade_table F Q (n+1)
    obtain ⟨z,⟨_,hy⟩|⟨hx,_⟩⟩ := eqd (e.trans k)
    · have yy : y*p=y := by rw [hy,mul_assoc,e]
      have ab : a*b=b := by unfold b; rw [← mul_assoc,← mul_assoc,ia]
      refine ⟨u,v*b,hu,yy ▸ table.mul hv hb,?_⟩
      rw [← mul_assoc]
      exact (le_of_eq ab.symm).trans (mono hl le_rfl)
    have xx : p*x=x := by rw [hx,← mul_assoc,e]
    have ba : b*a=b := by unfold b; rw [mul_assoc,ia]
    refine ⟨b*u,v,xx ▸ table.mul hb hu,hv,?_⟩
    rw [mul_assoc b u v]
    exact (le_of_eq ba.symm).trans (mono le_rfl hl)

end Covering
