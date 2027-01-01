module

public import Covering.Tests
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section
open Set Filter Topology
namespace Covering

variable {W A : Type} [Monoid W]

def Stable (q t : W) (U : Set W) := ∀ a b, a*q*b ∈ U → a*t*b ∈ U

/-- Duplicate the central factor using its inverse in the local group.
One copy lies wholly to one side of any proposed cut. -/
theorem stable_product (eqd : Equidivisible W) {q r t : W}
    (dup : q*r*q=q) (left : q*r*t=t) (right : t*r*q=t)
    {U V : Set W} (hu : Stable q t U) (hv : Stable q t V) :
    Stable q t (setMul U V) := by
  rintro a b ⟨x,hx,y,hy,e⟩
  have cut : (a*q*r)*(q*b) = x*y := by
    rw [e,← mul_assoc,mul_assoc a q r,mul_assoc a (q*r) q,dup]
  obtain ⟨z,⟨h,k⟩|⟨h,k⟩⟩ := eqd cut
  · have h' := hv z b (by rwa [mul_assoc,← k])
    refine ⟨x,hx,z*t*b,h',?_⟩
    rw [← mul_assoc,← mul_assoc,← h,mul_assoc a q r,mul_assoc a (q*r) t,left]
  have h' := hu a (r*z) (by rwa [← mul_assoc,← h])
  refine ⟨a*t*(r*z),h',y,hy,?_⟩
  rw [mul_assoc,mul_assoc r,← k,← mul_assoc r,← mul_assoc,← mul_assoc,mul_assoc a t r,mul_assoc a (t*r) q,right]

variable [TopologicalSpace W]

/-- Marked products and finite unions, with downward closed gaps. -/
inductive Polynomial (letter : A → W) (R : Comparison W) : Set W → Prop where
  | gap {U} : (∀ {x y}, R.rel x y → y ∈ U → x ∈ U) → Polynomial letter R U
  | union {U V} : Polynomial letter R U → Polynomial letter R V → Polynomial letter R (U ∪ V)
  | mark {U V} (a : A) : Polynomial letter R U → Polynomial letter R V →
      Polynomial letter R (setMul (setMul U {letter a}) V)

variable [FirstCountableTopology W] [T2Space W] [ContinuousMul W] [CompactSpace W]

theorem omega_inverse {w e : W} (lim : Tendsto (fun n : ℕ => w ^ n.factorial) atTop (𝓝 e)) :
    ∃ r, w*r=e ∧ r*w=e ∧ w*e=e*w := by
  obtain ⟨r,φ,hφ,h⟩ := CompactSpace.tendsto_subseq (fun n : ℕ => w ^ (n.factorial-1))
  have h1 : w*r=e := by
    apply tendsto_nhds_unique ((tendsto_const_nhds (x := w)).mul h)
    apply (lim.comp hφ.tendsto_atTop).congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply,← pow_succ',Nat.sub_add_cancel (Nat.factorial_pos _)]
  have h2 : r*w=e := by
    apply tendsto_nhds_unique (h.mul (tendsto_const_nhds (x := w)))
    apply (lim.comp hφ.tendsto_atTop).congr'
    exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply,← pow_succ,Nat.sub_add_cancel (Nat.factorial_pos _)]
  exact ⟨r,h1,h2,by calc
    w*e = w*(r*w) := congrArg (w*·) h2.symm
    _ = e*w := by rw [← mul_assoc,h1]⟩

omit [CompactSpace W] in
theorem finite_middle (D : Words A W) {a b q : W} {l : List A} (h : a*q*b = D.word l) :
    ∃ k, D.word k = q := by
  obtain ⟨i,_,_,hi,_⟩ := D.finite_cut h
  obtain ⟨_,k,_,_,hk⟩ := D.finite_cut hi.symm
  exact ⟨k,hk⟩

omit [CompactSpace W] in
theorem finite_omega_succ (D : Words A W) {w e r : W} (idem : e*e=e) (inv : w*r=e)
    {l : List A} (h : D.word l = e*w) : w=1 := by
  obtain ⟨i,_,_,hi,_⟩ := D.finite_cut h.symm
  have hh : i++i = i := D.inj (by rw [D.append,hi,idem])
  have hlen := congrArg List.length hh
  simp only [List.length_append] at hlen
  have hnil : i = [] := List.length_eq_zero_iff.mp (by omega)
  rw [hnil,D.nil] at hi
  obtain ⟨j,k,hjk,hj,_⟩ := D.finite_cut (inv.trans (hi.symm.trans D.nil.symm))
  simp only [List.append_eq_nil_iff] at hjk
  rw [hjk.1,D.nil] at hj
  exact hj.symm

theorem insertion (D : Words A W) (R : Comparison W)
    (mul : ∀ {a b c d}, R.rel a b → R.rel c d → R.rel (a*c) (b*d))
    (unit : ∀ x, R.rel x 1 → x=1)
    (T : Tests W) (poly : ∀ U ∈ T.sets, Polynomial (fun a => D.word [a]) R U)
    {w v e : W} (lim : Tendsto (fun n : ℕ => w ^ n.factorial) atTop (𝓝 e))
    (idem : e*e=e) (le : R.rel v w) : T.compare.rel (e*w) (e*v*e) := by
  obtain ⟨r,hr,hr',comm⟩ := omega_inverse lim
  let q := e*w
  let t := e*v*e
  have qr : q*r=e := by unfold q; rw [mul_assoc,hr,idem]
  have rq : r*q=e := by unfold q; rw [← comm,← mul_assoc,hr',idem]
  have dup : q*r*q=q := by rw [qr]; unfold q; rw [← mul_assoc,idem]
  have left : q*r*t=t := by rw [qr]; unfold t; rw [← mul_assoc,← mul_assoc,idem]
  have right : t*r*q=t := by rw [mul_assoc,rq]; unfold t; rw [mul_assoc,idem]
  have small : R.rel t q := by
    have hh := mul (mul (R.refl e) le) (R.refl e)
    rwa [mul_assoc e w e,comm,← mul_assoc,idem] at hh
  have letter (a : A) : Stable q t {D.word [a]} := by
    intro i j h
    obtain ⟨k,hk⟩ := finite_middle D (l := [a]) (a := i) (b := j) (q := q) h
    have hw := finite_omega_succ D idem hr hk
    have hv := unit v (hw ▸ le)
    have eq : t = q := by simp only [t,q,hv,hw,mul_one,idem]
    rwa [eq]
  intro U hU h
  have stable : Stable q t U := by
    have hu := poly U hU
    clear h hU
    induction hu with
    | gap hd => exact fun a b => hd (mul (mul (R.refl a) small) (R.refl b))
    | union _ _ hi hj =>
      exact fun a b k => k.elim (fun h' => Or.inl (hi a b h')) (fun h' => Or.inr (hj a b h'))
    | mark a _ _ hi hj =>
      exact stable_product D.equidivisible dup left right
        (stable_product D.equidivisible dup left right hi (letter a)) hj
  simpa only [one_mul,mul_one] using stable 1 1 (by simpa only [one_mul,mul_one] using h)

end Covering
