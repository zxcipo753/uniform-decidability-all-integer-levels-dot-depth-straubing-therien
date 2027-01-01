module

public import Covering.Simon

@[expose] public section
open Set
namespace Covering
namespace Free

variable {A : Type}

structure Observer (A : Type) (n : ℕ) where
  read : List A → Fin n
  times : Fin n → Fin n → Fin n
  app : ∀ u v, read (u++v) = times (read u) (read v)

instance [Finite A] (n : ℕ) : Finite (Observer A n) := by
  apply Finite.of_injective (fun o : Observer A n => (o.times,o.read [],fun a => o.read [a]))
  rintro ⟨f,t,h⟩ ⟨g,u,k⟩ e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl,h0,h1⟩ := e
  have eq : f=g := by
    funext w
    induction w with
    | nil => exact h0
    | cons a w ih =>
      rw [show a::w=[a]++w from rfl,h,k,ih,congrFun h1 a]
  subst g
  rfl

def short : List A → Option (Option A)
  | [] => some none
  | [a] => some (some a)
  | _::_::_ => none

theorem short_congr {i j u v : List A} (e : short i=short j) (f : short u=short v) :
    short (i++u) = short (j++v) := by
  have aux (x : List A) : x=[] ∨ (∃ a, x=[a]) ∨ ∃ a b l, x=a::b::l := by
    rcases x with _|⟨a,_|⟨b,l⟩⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨_,rfl⟩)
    exact Or.inr (Or.inr ⟨_,_,_,rfl⟩)
  rcases aux i with rfl|⟨a,rfl⟩|⟨a,b,l,rfl⟩ <;>
    rcases aux j with rfl|⟨c,rfl⟩|⟨c,d,k,rfl⟩ <;> simp [short] at e ⊢
  · exact f
  subst c
  rcases aux u with rfl|⟨p,rfl⟩|⟨p,q,r,rfl⟩ <;>
    rcases aux v with rfl|⟨s,rfl⟩|⟨s,t,w,rfl⟩ <;> simp [short] at f ⊢

def Code (A : Type) : ℕ → Type :=
  Nat.rec.{2} (Option (Option A)) fun n prev =>
    (Observer A (n+1) → Fin (n+1)) × prev × Set (prev × prev)

theorem Code_zero (A : Type) : Code A 0 = Option (Option A) := rfl
theorem Code_succ (A : Type) (n : ℕ) :
    Code A (n+1) = ((Observer A (n+1) → Fin (n+1)) × Code A n × Set (Code A n × Code A n)) := rfl

def observe : (n : ℕ) → List A → Code A n
  | 0, w => short w
  | n+1, w => (fun o => o.read w,observe n w,
      {p | ∃ i j, i++j=w ∧ observe n i=p.1 ∧ observe n j=p.2})

instance [Finite A] (n : ℕ) : Finite (Code A n) := by
  induction n with
  | zero => rw [Code_zero]; infer_instance
  | succ n ih => rw [Code_succ]; infer_instance

theorem obs_next {n : ℕ} {u v : List A} :
    observe (n+1) u = observe (n+1) v ↔
    (fun o : Observer A (n+1) => o.read u) = (fun o => o.read v) ∧
    observe n u=observe n v ∧
    {p : Code A n × Code A n | ∃ i j, i++j=u ∧ observe n i=p.1 ∧ observe n j=p.2} =
    {p : Code A n × Code A n | ∃ i j, i++j=v ∧ observe n i=p.1 ∧ observe n j=p.2} := by
  change ((_,_,_) : (Observer A (n+1) → Fin (n+1)) × Code A n × Set (Code A n × Code A n)) =
    (_,_,_) ↔ _
  refine Iff.trans Prod.ext_iff (and_congr_right fun _ => Prod.ext_iff)

theorem forget {n k : ℕ} {u v : List A} (le : n ≤ k) (e : observe k u=observe k v) :
    observe n u=observe n v := by
  induction le with
  | refl => exact e
  | step _ ih => exact ih (obs_next.mp e).2.1

theorem cut {n : ℕ} {u v w : List A} (e : observe (n+1) (u++v) = observe (n+1) w) :
    ∃ a b, a++b=w ∧ observe n a=observe n u ∧ observe n b=observe n v :=
  (Set.ext_iff.mp (obs_next.mp e).2.2 (observe n u, observe n v)).mp ⟨u, v, rfl, rfl, rfl⟩

theorem congr_cut {n : ℕ}
    (mul : ∀ {a b c d : List A}, observe n a=observe n b → observe n c=observe n d →
      observe n (a++c)=observe n (b++d))
    {x y z t : List A} (e : observe (n+1) x=observe (n+1) y)
    (f : observe (n+1) z=observe (n+1) t)
    {i j} (eq : i++j=x++z) :
    ∃ a b, a++b=y++t ∧ observe n a=observe n i ∧ observe n b=observe n j := by
  rcases List.append_eq_append_iff.mp eq with ⟨l,rfl,rfl⟩|⟨l,rfl,rfl⟩
  · obtain ⟨a,b,rfl,ha,hb⟩ := cut e
    exact ⟨a,b++t,(List.append_assoc _ _ _).symm,ha,mul hb (forget (Nat.le_succ _) f.symm)⟩
  obtain ⟨a,b,rfl,ha,hb⟩ := cut f
  exact ⟨y++a,b,List.append_assoc _ _ _,mul (forget (Nat.le_succ _) e.symm) ha,hb⟩

theorem app_congr {n : ℕ} {x y z t : List A} (e : observe n x=observe n y)
    (f : observe n z=observe n t) : observe n (x++z)=observe n (y++t) :=
  Nat.rec
    (motive := fun m => ∀ {x y z t : List A},
      observe m x = observe m y → observe m z = observe m t →
      observe m (x ++ z) = observe m (y ++ t))
    (fun {_ _ _ _} e f => short_congr e f)
    (fun _ ih {x y z t} e f =>
      let eq := obs_next.mp e
      let fq := obs_next.mp f
      obs_next.mpr
        (And.intro
          (funext fun o =>
            Eq.trans (o.app x z)
              (Eq.trans
                (Eq.trans
                  (congrArg (fun a => o.times a (o.read z)) (congrFun eq.1 o))
                  (congrArg (fun b => o.times (o.read y) b) (congrFun fq.1 o)))
                (o.app y t).symm))
          (And.intro (ih eq.2.1 fq.2.1)
            (Set.ext fun _ =>
              Iff.intro
                (fun hp => Exists.elim hp fun _ hi => Exists.elim hi fun _ hj =>
                  Exists.elim (congr_cut ih e f hj.1) fun a ha => Exists.elim ha fun b hb =>
                    Exists.intro a (Exists.intro b
                      (And.intro hb.1 (And.intro (hb.2.1.trans hj.2.1) (hb.2.2.trans hj.2.2)))))
                (fun hp => Exists.elim hp fun _ hi => Exists.elim hi fun _ hj =>
                  Exists.elim (congr_cut ih e.symm f.symm hj.1) fun a ha => Exists.elim ha fun b hb =>
                    Exists.intro a (Exists.intro b
                      (And.intro hb.1 (And.intro (hb.2.1.trans hj.2.1) (hb.2.2.trans hj.2.2)))))))))
    n e f

theorem isolates (u : List A) : ∃ n, ∀ v, observe n u=observe n v → v=u := by
  induction u with
  | nil =>
    refine ⟨0,?_⟩
    intro v e
    change short []=short v at e
    rcases v with _|⟨a,_|⟨b,l⟩⟩ <;> simp [short] at e ⊢
  | cons a u ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    intro v h
    rw [show a::u=[a]++u from rfl] at h
    obtain ⟨i,j,rfl,hi,hj⟩ := cut h
    have he := forget (Nat.zero_le n) hi
    rw [hn j hj.symm]
    change short i=short [a] at he
    rcases i with _|⟨b,_|⟨c,l⟩⟩ <;> simp [short] at he ⊢
    exact he

end Free
end Covering
