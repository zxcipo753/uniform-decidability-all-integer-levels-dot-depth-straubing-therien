module

public import Covering.Completion

@[expose] public section
open Set Topology Filter
namespace Covering
namespace Free

variable {A : Type} [Finite A]

theorem refines (n : ℕ) (x y z : Word A) (hz : coord (n+1) (x*y)=coord (n+1) z) :
    ∃ u v, coord n x=coord n u ∧ coord n y=coord n v ∧ u*v=z := by
  obtain ⟨i,hi⟩ := approx x (n+1)
  obtain ⟨j,hj⟩ := approx y (n+1)
  let B := {p : Word A × Word A | coord n x=coord n p.1 ∧ coord n y=coord n p.2}
  let f : Word A × Word A → Word A := fun p => p.1*p.2
  have closed : IsClosed (f '' B) :=
    (((cylinder n x).isClosed.prod (cylinder n y).isClosed).isCompact.image
      (continuous_fst.mul continuous_snd)).isClosed
  have mem : z ∈ f '' B := by
    by_contra neg
    obtain ⟨w,hw,hno⟩ := dense.exists_mem_open
      ((cylinder (n+1) (x*y)).isOpen.inter closed.isOpen_compl) ⟨z,hz,neg⟩
    have e : proj (n+1) (i++j)=proj (n+1) w := by
      change proj (n+1) i * proj (n+1) j = _
      rw [← hi,← hj]
      exact hw
    obtain ⟨a,b,rfl,ha,hb⟩ := cut ((proj_iff _).mp e)
    have hi' : coord n x=coord n (word i) := coord_lower (Nat.le_succ n) hi
    have hj' : coord n y=coord n (word j) := coord_lower (Nat.le_succ n) hj
    exact hno ⟨(word a,word b),⟨hi'.trans ((proj_iff n).mpr ha.symm),
      hj'.trans ((proj_iff n).mpr hb.symm)⟩,rfl⟩
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,e⟩ := mem
  exact ⟨u,v,hu,hv,e⟩

theorem open_mul : IsOpenMap (fun p : Word A × Word A => p.1*p.2) := by
  intro U ho
  rw [isOpen_iff_forall_mem_open]
  rintro _ ⟨⟨x,y⟩,h,rfl⟩
  obtain ⟨P,Q,hp,hq,hx,hy,k⟩ := isOpen_prod_iff.mp ho x y h
  obtain ⟨i,hi⟩ := cylinder_basis x P hp hx
  obtain ⟨j,hj⟩ := cylinder_basis y Q hq hy
  refine ⟨_,?_,(cylinder (max i j+1) (x*y)).isOpen,rfl⟩
  intro z hz
  obtain ⟨u,v,hu,hv,e⟩ := refines (max i j) x y z hz
  exact ⟨(u,v),k ⟨hi u (coord_lower (le_max_left _ _) hu),
    hj v (coord_lower (le_max_right _ _) hv)⟩,e⟩

def words (A : Type) [Finite A] : Words A (Word A) where
  word := word
  nil := rfl
  append := word_append
  inj := injective
  dense := dense
  isolated := isolated
  openMul := open_mul

instance : FirstCountableTopology (Word A) := by
  have h : Topology.IsInducing (fun x : Word A => x.val) := ⟨rfl⟩
  exact h.firstCountableTopology

theorem cuts :
    (∀ {x y : Word A} {w : ℕ → Word A}, Tendsto w atTop (𝓝 (x*y)) →
      ∃ a b : ℕ → Word A, (∀ n, a n*b n=w n) ∧ Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 y)) ∧
    Equidivisible (Word A) ∧
    ∀ {x y : Word A} {u : List A}, x*y=word u → ∃ a b, a++b=u ∧ word a=x ∧ word b=y :=
  ⟨(words A).lift_cuts,(words A).equidivisible,(words A).finite_cut⟩

theorem enlargement {B D : Type} [Monoid B] [Monoid D] [Finite B] [Finite D] [PartialOrder D]
    (F : Word A → B → Prop) (P : Word A → D)
    (hc : ∀ b, IsClosed {w | F w b}) (cl : ∀ e, IsClosed {w | e ≤ P w})
    (hm : ∀ x y, P (x*y)=P x*P y)
    (mono : ∀ {a b c d : D}, a ≤ b → c ≤ d → a*c ≤ b*d) :
    FullAt (fullAlgebra D) F P (Nat.card (B × D)) :=
  Covering.enlargement ⟨precision A,open_mul,F,hc,P,cl,hm,mono⟩

theorem finite_power {M : Type} [Monoid M] [Finite M] (x : M) :
    ∃ e, e*e=e ∧ ∀ᶠ n : ℕ in atTop, x^n.factorial=e := by
  have ni : ¬Function.Injective (fun i : ℕ => x^i) :=
    fun h => (infinite_range_of_injective h) (Set.toFinite _)
  have rep : ∃ i j : ℕ, i < j ∧ x^i=x^j := by
    obtain ⟨i,j,e,ne⟩ := Function.not_injective_iff.mp ni
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨i,j,h,e⟩
    exact ⟨j,i,h,e.symm⟩
  obtain ⟨i,j,h,e⟩ := rep
  let k := (j-i)*(i+1)
  have hk : 0 < k := Nat.mul_pos (by omega) (by omega)
  have hi : i ≤ k := le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_left _ (by omega))
  have step : x^k*x^(j-i)=x^k := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le hi
    rw [hd,Nat.add_comm i d,pow_add,mul_assoc,← pow_add,Nat.add_sub_of_le h.le,← e]
  have repeat_step (d : ℕ) : x^k*x^((j-i)*d)=x^k := by
    induction d with
    | zero => simp
    | succ d ih => rw [Nat.mul_succ,pow_add,← mul_assoc,ih,step]
  have id := repeat_step (i+1)
  refine ⟨x^k,id,?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨r,hr⟩ := Nat.dvd_factorial hk hn
  have pos := Nat.factorial_pos n
  rw [hr] at pos ⊢
  cases r with
  | zero => simp at pos
  | succ r =>
    rw [Nat.mul_succ,Nat.add_comm,pow_add]
    exact (show x^k*x^(k*r)=x^k by
      rw [show k*r=(j-i)*((i+1)*r) from Nat.mul_assoc _ _ _]
      exact repeat_step _)

omit [Finite A] in
theorem coord_pow (x : Word A) (k n : ℕ) : coord n (x^k) = (coord n x)^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ,pow_succ]
    exact congrArg (fun y => y * coord n x) ih

theorem omega_limit (w : Word A) :
    ∃ e, e*e=e ∧ Tendsto (fun n : ℕ => w^n.factorial) atTop (𝓝 e) := by
  choose e hi he using fun i => finite_power (coord i w)
  have lim : Tendsto (fun n : ℕ => (w^n.factorial).val) atTop (𝓝 e) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [nhds_discrete,tendsto_pure]
    exact (he i).mono fun n hn => (coord_pow w _ i).trans hn
  have mem : e ∈ (diagonal A).topologicalClosure :=
    (diagonal A).isClosed_topologicalClosure.mem_of_tendsto lim
      (Eventually.of_forall fun n => (w^n.factorial).property)
  exact ⟨⟨e,mem⟩,Subtype.ext (funext hi),tendsto_subtype_rng.mpr lim⟩

end Free
end Covering
