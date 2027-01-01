module

public import Covering.Alphabet

@[expose] public section
open Set Topology Filter
namespace Covering
namespace Free
variable {A : Type} [Finite A]

theorem pol_stable (B : Tests (Word A)) {e w v : Word A}
    (lim : Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e))
    (idem : e*e=e) (emp : w=1 → v=1)
    (base : ∀ U ∈ B.sets, Stable (e*w) (e*v*e) U) :
    ∀ U ∈ (pol B).sets, Stable (e*w) (e*v*e) U := by
  obtain ⟨r,hr,hr',comm⟩ := omega_inverse lim
  let q := e*w
  let t := e*v*e
  have qr : q*r=e := by unfold q; rw [mul_assoc,hr,idem]
  have rq : r*q=e := by unfold q; rw [← comm,← mul_assoc,hr',idem]
  have dup : q*r*q=q := by rw [qr]; unfold q; rw [← mul_assoc,idem]
  have left : q*r*t=t := by rw [qr]; unfold t; rw [← mul_assoc,← mul_assoc,idem]
  have right : t*r*q=t := by rw [mul_assoc,rq]; unfold t; rw [mul_assoc,idem]
  have product := fun {U V : Lang A} => stable_product (words A).equidivisible
    dup left right (U := U) (V := V)
  have atomic (a : A) : Stable q t {word [a]} := by
    intro i j h
    obtain ⟨k,hk⟩ := finite_middle (words A) (l := [a]) (a := i) (b := j) (q := q) h
    have hw := finite_omega_succ (words A) idem hr hk
    have eq : t=q := by simp only [t,q,emp hw,hw,mul_one,idem]
    rwa [eq]
  have mon (L) (hl : Monomial B L) : Stable q t L := by
    induction hl with
    | gap h => exact base _ h
    | step a h _ ih =>
      rw [mark_eq]
      exact product (product (base _ h) (atomic a)) ih
  intro U hu i j h
  obtain ⟨L,hl,hx,sub⟩ := hu.2 _ h
  exact sub (mon L hl i j hx)

namespace Alphabet
variable (a : Alphabet A)

theorem stable₁ {e w v : Word A}
    (lim : Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e))
    (idem : e*e=e) (he : a.alph v=a.alph w) :
    ∀ U ∈ a.P₁.sets, Stable (e*w) (e*v*e) U := by
  apply pol_stable a.AT lim idem (fun h => a.empty_word _ (he.trans
    ((congrArg a.alph h).trans a.alph_one)))
  intro U hu i j h
  apply hu.2 _ _ _ h
  simp only [a.mul,he]
  ext
  simp only [mem_union]
  tauto

theorem stable₂ {e w v : Word A}
    (lim : Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e))
    (idem : e*e=e) (le : a.P₁.compare.rel v w) :
    ∀ U ∈ a.P₂.sets, Stable (e*w) (e*v*e) U := by
  have he := a.alph_low le
  have before := a.stable₁ lim idem he
  have m := a.comparison₁
  have small : a.P₁.compare.rel (e*v*e) (e*w) := by
    obtain ⟨_,_,_,comm⟩ := omega_inverse lim
    have h := m.mul (m.mul (a.P₁.compare.refl e) le) (a.P₁.compare.refl e)
    rwa [mul_assoc e w e,comm,← mul_assoc,idem] at h
  apply pol_stable (bool a.P₁) lim idem (fun h => a.empty_word _ (he.trans
    ((congrArg a.alph h).trans a.alph_one)))
  intro U hu i j h
  have rev := m.mul (m.mul (a.P₁.compare.refl i) small) (a.P₁.compare.refl j)
  have fw : a.P₁.compare.rel (i*(e*w)*j) (i*(e*v*e)*j) := fun L hl => before L hl i j
  exact (a.P₁.bool_same hu ⟨fw,rev⟩).mp h

theorem insertion₁ {e w v : Word A}
    (lim : Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e))
    (idem : e*e=e) (le : a.AT.compare.rel v w) : a.P₁.compare.rel (e*w) (e*v*e) := by
  intro U hu hx
  simpa only [one_mul,mul_one] using a.stable₁ lim idem ((a.zeroth v w).mp le)
    U hu 1 1 (by simpa only [one_mul,mul_one] using hx)

theorem insertion₂ {e w v : Word A}
    (lim : Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e))
    (idem : e*e=e) (le : a.P₁.compare.rel v w) : a.P₂.compare.rel (e*w) (e*v*e) := by
  intro U hu hx
  simpa only [one_mul,mul_one] using a.stable₂ lim idem le
    U hu 1 1 (by simpa only [one_mul,mul_one] using hx)

end Alphabet
end Free
end Covering
