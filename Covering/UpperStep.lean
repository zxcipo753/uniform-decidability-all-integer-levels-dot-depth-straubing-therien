module

public import Covering.LowerStep

@[expose] public section
open Set
namespace Covering
namespace Setting
variable {A W M X : Type} [TopologicalSpace W] [Monoid W] [Monoid M]
variable (S : Setting A W M)

/-- A block dedicated to one middle set and its first label. Both
outside sets and all their labels remain free choices. -/
def hit (E : Families M) (d : ℕ) (x : W) (U : Set M) (s : M) :=
  ∀ P ∈ E.val, ∀ V ∈ E.val, ∀ i ∈ P, ∀ j ∈ V,
    ∃ y, S.hi.rel x y ∧ S.μ y=i*s*j ∧ S.follows (setMul (setMul P U) V) d y

theorem hit_left {E : Families M} (he : E*E=E) {d : ℕ} {x y : W} {U : Set M} {s : M}
    (h : S.hit E d x U s) (k : S.upperGame E (d+1) y) : S.hit E d (x*y) U s := by
  intro P hp V hv i hi j hj
  have hV : V ∈ (E*E).val := by rwa [he]
  obtain ⟨_,B,hb,C,hc,sub⟩ := hV
  obtain ⟨b,hb',c,hc',rfl⟩ := sub hj
  obtain ⟨p,hp',ep,fp⟩ := h P hp B hb i hi b hb'
  have r := k _ hc
  rw [follows] at r
  obtain ⟨q,hq,eq,fq⟩ := r c hc'
  refine ⟨p*q,S.law₂.mul hp' hq,by rw [S.mul,ep,eq,mul_assoc (i*s)],?_⟩
  refine S.follows_mono ?_ (S.follows_mul fp fq)
  rintro _ ⟨l,hl,v,hm,rfl⟩
  obtain ⟨a,ha,t,ht,rfl⟩ := sub hm
  exact ⟨l*a,⟨l,hl,a,ha,rfl⟩,t,ht,mul_assoc _ _ _⟩

theorem hit_right {E : Families M} (he : E*E=E) {d : ℕ} {x y : W} {U : Set M} {s : M}
    (k : S.upperGame E (d+1) x) (h : S.hit E d y U s) : S.hit E d (x*y) U s := by
  intro P hp V hv i hi j hj
  have hP : P ∈ (E*E).val := by rwa [he]
  obtain ⟨_,B,hb,C,hc,sub⟩ := hP
  obtain ⟨b,hb',c,hc',rfl⟩ := sub hi
  have r := k _ hb
  rw [follows] at r
  obtain ⟨p,hp',ep,fp⟩ := r b hb'
  obtain ⟨q,hq,eq,fq⟩ := h C hc V hv c hc' j hj
  refine ⟨p*q,S.law₂.mul hp' hq,by simp only [S.mul,ep,eq,mul_assoc],?_⟩
  refine S.follows_mono ?_ (S.follows_mul fp fq)
  rintro _ ⟨_,⟨l,hl,u,hu,rfl⟩,v,hm,rfl⟩
  obtain ⟨a,ha,t,ht,rfl⟩ := sub hl
  exact ⟨a,ha,t*u*v,⟨t*u,⟨t,ht,u,hu,rfl⟩,v,hm,rfl⟩,by simp only [mul_assoc]⟩

theorem hits_game {E Z : Families M} {d : ℕ} {x : W}
    (h : ∀ U ∈ Z.val, ∀ s ∈ U, S.hit E d x U s) : S.upperGame (E*Z*E) (d+1) x := by
  rintro T ⟨_,B,⟨_,P,hp,U,hu,hb⟩,V,hv,ht⟩
  rw [follows]
  intro a ha
  obtain ⟨b,hb',j,hj,rfl⟩ := ht ha
  obtain ⟨i,hi,s,hs,rfl⟩ := hb hb'
  obtain ⟨y,hy,ey,fy⟩ := h U hu s hs P hp V hv i hi j hj
  refine ⟨y,hy,ey,S.follows_mono ?_ fy⟩
  intro m hm
  obtain ⟨b,hb',v,hv',rfl⟩ := ht hm
  exact ⟨b,hb hb',v,hv',rfl⟩

variable [CompactSpace W] [T2Space W]
variable [Fintype X] {G : Frame X (Color M)} {K N : ℕ}
variable (anti : ∀ i j, G.rel i j → G.rel j i → i=j)
    (cons : consistent G (Table S.atoms S.alph G K))
    (old : S.smaller G K N)
include anti cons old

theorem single_block {ω : W → W} (power : S.Powers ω)
    {a : Color M} {L : Lower M} {Z : Families M} {d n : ℕ}
    (hm : a.label*a.label=a.label) (he : a.upper*a.upper=a.upper) (hl : timesLower L L=L)
    (hj : joint G a L Z) (bound : weight (d+1) (a.level.val+1) M + n ≤ N)
    {U : Set M} (hu : U ∈ Z.val) {s : M} (hs : s ∈ U) :
    ∃ x, S.μ x=a.label ∧ S.upperGame a.upper (d+1) x ∧ S.lowerGame L n x ∧
      S.hit a.upper d x U s := by
  have drop := weight_drop d a.level.val M
  obtain ⟨v,w,mv,fv,hvw,mw,uw,lw⟩ := S.joint_response anti cons old hj hu hs d n (by omega)
  obtain ⟨⟨_,fu,_⟩,mx,ux,lx⟩ := S.flanks power hm he hl mw uw lw
  refine ⟨ω w*w,mx,ux,lx,?_⟩
  intro P hp V hv i hi j hj'
  have p := fu P hp
  have q := fu V hv
  rw [follows] at p q
  obtain ⟨l,hl',ml,fl⟩ := p i hi
  obtain ⟨r,hr,mr,fr⟩ := q j hj'
  exact ⟨l*v*r,S.hi.trans (power.high v w hvw)
    (S.law₂.mul (S.law₂.mul hl' (S.hi.refl v)) hr),by rw [S.mul,S.mul,ml,mv,mr],
    S.follows_mul (S.follows_mul fl fv) fr⟩

theorem upper_step [Finite M] {ω : W → W} (power : S.Powers ω)
    {a : Color M} {L : Lower M} {Z : Families M} {d n : ℕ}
    (prev : S.servesAll a L d n)
    (hm : a.label*a.label=a.label) (he : a.upper*a.upper=a.upper) (hl : timesLower L L=L)
    (hj : joint G a L Z) (hs : a.level.val+1 < H M + 1)
    (bound : weight d (a.level.val+1) M + n ≤ N) :
    S.servesAll ⟨a.label,a.upper*Z*a.upper,⟨a.level.val+1,hs⟩⟩ L d n := by
  classical
  obtain ⟨w,mw,uw,lw⟩ := prev
  cases d with
  | zero => exact ⟨w,mw,fun _ _ => trivial,lw⟩
  | succ d =>
    let I := {p : Set M × M // p.1 ∈ Z.val ∧ p.2 ∈ p.1}
    let _ := Fintype.ofFinite I
    have blocks (f : Finset I) : ∃ x, S.μ x=a.label ∧ S.upperGame a.upper (d+1) x ∧
        S.lowerGame L n x ∧ ∀ i ∈ f, S.hit a.upper d x i.val.1 i.val.2 := by
      induction f using Finset.induction_on with
      | empty => exact ⟨w,mw,uw,lw,by simp⟩
      | @insert i f _ ih =>
        obtain ⟨x,mx,ux,lx,hx⟩ := ih
        obtain ⟨y,my,uy,ly,hy⟩ := S.single_block anti cons old power hm he hl hj bound
          i.property.1 i.property.2
        refine ⟨x*y,by rw [S.mul,mx,my,hm],he ▸ S.upper_mul_game ux uy,
          hl ▸ S.lower_mul_game lx ly,?_⟩
        intro j hj'
        rcases Finset.mem_insert.mp hj' with rfl|h
        · exact S.hit_right he ux hy
        exact S.hit_left he (hx j h) uy
    obtain ⟨x,mx,_,lx,hx⟩ := blocks Finset.univ
    exact ⟨x,mx,S.hits_game fun U hu s h => hx ⟨(U,s),hu,h⟩ (Finset.mem_univ _),lx⟩

end Setting
end Covering
