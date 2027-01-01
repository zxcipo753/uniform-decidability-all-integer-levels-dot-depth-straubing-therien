module

public import Covering.Syntactic

@[expose] public section
open Set Filter
namespace Covering
namespace Free
variable {M A : Type} [Monoid M] [Fintype M] [DecidableEq M]

def stablePower (x : M) (n : ℕ) := decide (x^(n+1)*x^(n+1)=x^(n+1))

theorem stable_event (x : M) : ∃ n, stablePower x n=true ∨ false=true := by
  obtain ⟨e,h,he⟩ := finite_power x
  obtain ⟨n,hn⟩ := he.exists
  refine ⟨n.factorial-1,Or.inl ?_⟩
  rw [stablePower,decide_eq_true_eq,Nat.sub_add_cancel (Nat.factorial_pos _),hn,h]

def exponent (x : M) := (firstStop (stablePower x) (fun _ => false)
    (stable_event x) 0 (Nat.zero_le _)).val+1

def idPower (x : M) := x ^ exponent x

theorem id_power (x : M) : 0 < exponent x ∧ idPower x * idPower x = idPower x := by
  have h := (firstStop (stablePower x) (fun _ => false)
    (stable_event x) 0 (Nat.zero_le _)).property
  exact ⟨Nat.succ_pos _,of_decide_eq_true (h.resolve_right Bool.false_ne_true)⟩

def pairEquation (e s t : M) : Prop :=
  let z := e*s*e*t
  idPower z*z=idPower z*e*t*idPower z

def setEquation (q r s t e f : M) : Prop :=
  let a := idPower (e*q*f*r*e)
  let b := idPower (e*s*f*t*e)
  a*b=a*q*f*t*b

/-- An algorithm for finite covering families, supplied as an argument. -/
abbrev CoverEngine (A : Type) :=
  ∀ {J : Type} [Fintype J] [DecidableEq J], Machine A → (J → Machine A) → Bool

def correctEngine (B : LanguageFamily A) (C : CoverEngine A) :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (D : Machine A) (E : J → Machine A),
    C D E=true ↔ coversWords B D.lang (fun j => (E j).lang)

namespace Machine
variable [Fintype A] (D : Machine A) (C : CoverEngine A)

def pairTest (e s : D.Syntactic) := !(C (D.fiberMachine e) (fun _ : Unit => D.fiberMachine s))

def setTest (U : Finset D.Syntactic) := !(C (constant true) (fun i : U => D.fiberMachine i.val))

set_option synthInstance.maxSize 4096 in
def equations : Bool :=
  decide (∀ e s t : D.Syntactic, e*e=e → D.pairTest C e s=true →
    idPower (e*s*e*t)*(e*s*e*t)=idPower (e*s*e*t)*e*t*idPower (e*s*e*t)) &&
  decide (∀ q r s t e f : D.Syntactic, e*e=e → f*f=f →
    D.setTest C {q,r,s,t,e,f}=true →
    idPower (e*q*f*r*e)*idPower (e*s*f*t*e)=
      idPower (e*q*f*r*e)*q*f*t*idPower (e*s*f*t*e))

def Cpair (B : LanguageFamily A) (e s : D.Syntactic) :=
  ¬coversWords B {w | D.morphism w=e} (fun _ : Unit => {w | D.morphism w=s})

def Cset (B : LanguageFamily A) (U : Finset D.Syntactic) :=
  ¬coversWords B univ (fun i : U => {w | D.morphism w=i.val})

variable {C} {B : LanguageFamily A} (hc : correctEngine B C)
include hc

theorem pair_spec (e s) : D.pairTest C e s=true ↔ D.Cpair B e s := by
  rw [pairTest,Bool.not_eq_true',← Bool.not_eq_true,hc]
  simp only [Cpair,fiber_language]

theorem set_spec (U) : D.setTest C U=true ↔ D.Cset B U := by
  rw [setTest,Bool.not_eq_true',← Bool.not_eq_true,hc]
  simp only [Cset,fiber_language,universal]

theorem equations_spec : D.equations C=true ↔
    (∀ e s t, e*e=e → D.Cpair B e s → pairEquation e s t) ∧
    ∀ q r s t e f, e*e=e → f*f=f → D.Cset B {q,r,s,t,e,f} → setEquation q r s t e f := by
  simp only [equations,Bool.and_eq_true,decide_eq_true_eq,D.pair_spec hc,D.set_spec hc,pairEquation,setEquation]

end Machine
end Free
end Covering
