module

public import Covering.Paths

@[expose] public section
open Set
namespace Covering
variable {T Q : Type} [Monoid T] [Monoid Q]

namespace Scheme

def tailBlock (B C : Set T) := plus B ∪ C ∪ setMul C (plus B)
def chunk (B C : Set T) := setMul C (tailBlock B C)
def core (B C : Set T) :=
  plus B ∪ plus (chunk B C) ∪ setMul (plus B) (plus (chunk B C))
def normal (B C : Set T) := C ∪ core B C ∪ setMul (core B C) C

variable {B C : Set T}

theorem chunk_append {x b : T} (hx : x ∈ chunk B C) (hb : b ∈ B) : x*b ∈ chunk B C := by
  obtain ⟨c,hc,y,hy,rfl⟩ := hx
  rw [mul_assoc]
  refine ⟨c,hc,y*b,?_,rfl⟩
  rcases hy with (h|h)|⟨i,hi,j,hj,rfl⟩
  · exact Or.inl (Or.inl (Plus.append h (.one hb)))
  · exact Or.inr ⟨y,h,b,.one hb,rfl⟩
  exact Or.inr ⟨i,hi,j*b,Plus.append hj (.one hb),(mul_assoc _ _ _).symm⟩

theorem core_add {x b : T} (hx : x ∈ core B C) (hb : b ∈ B) : x*b ∈ core B C := by
  have last {t : T} (h : t ∈ plus (chunk B C)) : t*b ∈ plus (chunk B C) := by
    rcases Plus.ends h with ht|⟨i,j,hi,hj,rfl⟩
    · exact .one (chunk_append ht hb)
    rw [mul_assoc]
    exact hi.append (.one (chunk_append hj hb))
  rcases hx with (h|h)|⟨i,hi,j,hj,rfl⟩
  · exact Or.inl (Or.inl (Plus.append h (.one hb)))
  · exact Or.inl (Or.inr (last h))
  exact Or.inr ⟨i,hi,_,last hj,(mul_assoc _ _ _).symm⟩

theorem core_chunk {x b : T} (hx : x ∈ core B C) (hb : b ∈ chunk B C) : x*b ∈ core B C := by
  rcases hx with (h|h)|⟨i,hi,j,hj,rfl⟩
  · exact Or.inr ⟨_,h,_,.one hb,rfl⟩
  · exact Or.inl (Or.inr (Plus.append h (.one hb)))
  exact Or.inr ⟨i,hi,_,Plus.append hj (.one hb),(mul_assoc _ _ _).symm⟩

theorem normal_append {x b : T} (hx : x ∈ normal B C) (hb : b ∈ B ∪ C) :
    x*b ∈ normal B C := by
  have tail : b ∈ tailBlock B C := Or.inl (hb.imp_left fun h => .one h)
  rcases hx with (h|h)|⟨i,hi,j,hj,rfl⟩
  · exact Or.inl (Or.inr (Or.inl (Or.inr (.one ⟨_,h,_,tail,rfl⟩))))
  · rcases hb with hb|hb
    · exact Or.inl (Or.inr (core_add h hb))
    exact Or.inr ⟨x,h,b,hb,rfl⟩
  rw [mul_assoc]
  exact Or.inl (Or.inr (core_chunk hi ⟨_,hj,_,tail,rfl⟩))

theorem normal_plus : plus (B ∪ C) ⊆ normal B C := by
  have start (t) (ht : t ∈ B ∪ C) : t ∈ normal B C := by
    rcases ht with hb|hc
    · exact Or.inl (Or.inr (Or.inl (Or.inl (.one hb))))
    exact Or.inl (Or.inl hc)
  have all (z) (h : Plus (· ∈ B ∪ C) z) :
      z ∈ normal B C ∧ ∀ x ∈ normal B C, x*z ∈ normal B C := by
    induction h with
    | one h => exact ⟨start _ h,fun _ hx => normal_append hx h⟩
    | cons h _ ih =>
      exact ⟨ih.2 _ (start _ h),fun _ hx => by rw [← mul_assoc]; exact ih.2 _ (normal_append hx h)⟩
  exact fun x h => (all x h).1

variable {S : Scheme T Q}

theorem normal_good (b : S.good (plus B)) (c : S.good C) (v : S.good (plus (chunk B C))) :
    S.good (plus (B ∪ C)) := by
  have g : S.good (core B C) := S.union (S.union b v) (S.mul b v)
  exact S.sub (S.union (S.union c g) (S.mul g c)) normal_plus

theorem plus_in {U : Set Q} (closed : ∀ i ∈ U, ∀ j ∈ U, i*j ∈ U)
    {A : Set T} (ha : ∀ x ∈ A, S.tag x ∈ U) {x : T} (hx : x ∈ plus A) : S.tag x ∈ U := by
  change Plus (· ∈ A) x at hx
  induction hx with
  | one h => exact ha _ h
  | cons h _ ih => rw [S.hom]; exact closed _ (ha _ h) _ ih

theorem ideal_step {U A} (closed : ∀ i ∈ U, ∀ j ∈ U, i*j ∈ U)
    (ha : ∀ x ∈ A, S.tag x ∈ U) (hg : S.good A)
    {a}
    (inner : ∀ B ⊆ A, (∀ i ∈ B, S.tag i ≠ a) → S.good (plus B))
    (outer : ∀ V : Set T, S.good V → (∀ i ∈ V, S.tag i ∈ (a*·) '' U) → S.good (plus V)) :
    S.good (plus A) := by
  let B := {x ∈ A | S.tag x ≠ a}
  let C := {x ∈ A | S.tag x = a}
  have eq : A=B ∪ C := by ext; simp [B,C]; tauto
  have b := inner B (fun _ h => h.1) (fun _ h => h.2)
  have c : S.good C := S.sub hg fun _ h => h.1
  rw [eq]
  apply normal_good b c
  apply outer _ (S.mul c (S.union (S.union b c) (S.mul c b)))
  rintro _ ⟨x,hx,y,hy,rfl⟩
  refine ⟨y |> S.tag,?_,by rw [S.hom,hx.2]⟩
  have hB : ∀ z ∈ B, S.tag z ∈ U := fun _ hz => ha _ hz.1
  rcases hy with (h|h)|⟨i,hi,j,hj,rfl⟩
  · exact plus_in closed hB h
  · exact ha _ h.1
  rw [S.hom]
  exact closed _ (ha _ hi.1) _ (plus_in closed hB hj)

theorem bound [Finite Q] (S : Scheme T Q) (A : Set T) (hg : S.good A) : S.good (plus A) := by
  suffices ∀ U : Set Q, (∀ i ∈ U, ∀ j ∈ U, i*j ∈ U) →
      ∀ V : Set T, S.good V → (∀ x ∈ V, S.tag x ∈ U) → S.good (plus V) from
    this univ (fun _ _ _ _ => mem_univ _) A hg (fun _ _ => mem_univ _)
  intro U
  induction U using WellFounded.induction
      (WellFounded.onFun (f := Set.ncard) Nat.lt_wfRel.wf) with
  | h U outer =>
    intro closed V hv hu
    induction V using WellFounded.induction
        (WellFounded.onFun (f := fun V => (S.tag '' V).ncard) Nat.lt_wfRel.wf) with
    | h V inner =>
      by_cases h : ∀ i ∈ V, onto U (S.tag i)
      · exact group_case closed hu hv h
      push Not at h
      obtain ⟨i,hi,no⟩ := h
      let a := S.tag i
      have ea := hu i hi
      have sub : (a*·) '' U ⊂ U := by
        constructor
        · rintro _ ⟨q,hq,rfl⟩
          exact closed _ ea _ hq
        exact fun le => no fun z hz => le hz
      apply ideal_step (a := a) closed hu hv
      · intro B hb hn
        have lt : S.tag '' B ⊂ S.tag '' V := by
          refine ⟨image_mono hb,?_⟩
          intro k
          obtain ⟨j,hj,hji⟩ := k ⟨i,hi,rfl⟩
          exact hn j hj hji
        exact inner B (ncard_lt_ncard lt) (S.sub hv hb) fun x hx => hu x (hb hx)
      apply outer _ (ncard_lt_ncard sub)
      rintro _ ⟨x,hx,rfl⟩ y hy
      exact ⟨x*y,closed _ hx _ (sub.1 hy),(mul_assoc _ _ _).symm⟩

end Scheme
end Covering
