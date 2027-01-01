module

public import Covering.CutTranslation

@[expose] public section
open Set Filter
namespace Covering
namespace Free
namespace Pads
variable {A G P : Type} (D : Pads A G P)

theorem copy_base {U} (h : U ∈ dotDepth A 0) :
    D.Copy (straubing (Edge G P) 0) U := by
  classical
  intro s t x y
  have empty (w) (p : path s t w) : x++D.decode s t w++y=[] ↔ x++D.decode s t []++y=[] := by
    cases t with
    | none => rw [(path_none p).2]
    | some g => simp [decode,D.ne]
  have same (w) (p : path s t w) :
      x++D.decode s t w++y ∈ U ↔ x++D.decode s t []++y ∈ U := by
    simp only [dotDepth_zero] at h
    rcases h with rfl|rfl|rfl|rfl
    · exact Iff.rfl
    · exact empty w p
    · exact not_congr (empty w p)
    exact Iff.rfl
  by_cases e : x++D.decode s t []++y ∈ U
  · exact ⟨univ,Or.inr rfl,fun w p => iff_of_true (mem_univ _) ((same w p).mpr e)⟩
  exact ⟨∅,Or.inl rfl,fun w p => iff_of_false id (fun k => e ((same w p).mp k))⟩

variable {C : LanguageFamily A} {B : LanguageFamily (Edge G P)}

variable (d : ℕ → Pads A G P)
variable [Fintype A] [Finite G] [Finite P]

theorem copy_poly (repeatPad : ∀ i, ∃ u, ∀ n, (d n).pad i=repeats u n.factorial)
    (reg : ∀ U ∈ C, Regular U) (h : ∀ U ∈ C, ∀ᶠ n in atTop, (d n).Copy B U)
    {V} (k : Polynomial C V) :
    ∀ᶠ n in atTop, (d n).Copy {L | Polynomial B L} V := by
  classical
  have eventual (W) (e : Polynomial C W) :
      ∀ᶠ n in atTop, ∀ i, stableGap W ((d n).pad i) := by
    apply eventually_all.mpr
    intro i
    obtain ⟨u,hu⟩ := repeatPad i
    simp only [hu]
    exact stable_eventually (regular_poly reg e) u
  induction k with
  | empty => exact Eventually.of_forall fun _ _ _ _ _ => ⟨_,Polynomial.empty,fun _ _ => Iff.rfl⟩
  | base e =>
    filter_upwards [h _ e] with n hn
    intro s t x y
    obtain ⟨L,g,u⟩ := hn s t x y
    exact ⟨_,Polynomial.base g,u⟩
  | union _ _ a b =>
    filter_upwards [a,b] with n ha hb
    intro s t x y
    obtain ⟨L,g,u⟩ := ha s t x y
    obtain ⟨R,j,v⟩ := hb s t x y
    exact ⟨_,Polynomial.union g j,fun w p => or_congr (u w p) (v w p)⟩
  | mark a g j u v =>
    filter_upwards [u,v,eventual _ g,eventual _ j] with n hu hv hg hj
    exact (d n).copy_mark a hu hv hg hj

omit [Fintype A] [Finite G] [Finite P] in
theorem copy_boolean (h : ∀ U ∈ C, ∀ᶠ n in atTop, (d n).Copy B U)
    {V} (k : Algebra C V) : ∀ᶠ n in atTop, (d n).Copy {L | Algebra B L} V := by
  induction k with
  | top => exact Eventually.of_forall fun _ _ _ _ _ => ⟨_,Algebra.top,fun _ _ => Iff.rfl⟩
  | base e =>
    filter_upwards [h _ e] with n hn
    intro s t x y
    obtain ⟨L,g,u⟩ := hn s t x y
    exact ⟨_,Algebra.base g,u⟩
  | inter _ _ a b =>
    filter_upwards [a,b] with n ha hb
    intro s t x y
    obtain ⟨L,g,u⟩ := ha s t x y
    obtain ⟨R,j,v⟩ := hb s t x y
    exact ⟨_,Algebra.inter g j,fun w p => and_congr (u w p) (v w p)⟩
  | compl _ a =>
    filter_upwards [a] with n ha
    intro s t x y
    obtain ⟨L,g,u⟩ := ha s t x y
    exact ⟨_,Algebra.compl g,fun w p => not_congr (u w p)⟩

theorem copy_level (repeatPad : ∀ i, ∃ u, ∀ n, (d n).pad i=repeats u n.factorial) (k) :
    ∀ U ∈ dotDepth A k, ∀ᶠ n in atTop, (d n).Copy (straubing (Edge G P) k) U := by
  induction k with
  | zero => exact fun _ e => Eventually.of_forall fun _ => (d _).copy_base e
  | succ k ih =>
    intro U h
    exact copy_boolean d (C := {L | Polynomial (dotDepth A k) L})
      (fun _ e => copy_poly d repeatPad (regular_dd k) ih e) h

end Pads
namespace Input
variable {A M : Type} [Monoid M] (I : Input A M)

noncomputable def fill (n : ℕ) : Pads A I.Guard I.Piece where
  pad i := repeats (match i with | none => [] | some g => g.property.1.choose) n.factorial
  body u := u.property.choose
  ne g := by
    have h := g.property.1.choose_spec
    have ne : g.property.1.choose≠[] := fun k => g.property.2.2 (h.symm.trans (k ▸ I.nil))
    generalize hn : n.factorial = m
    cases m with
    | zero => exact (Nat.factorial_pos n).ne' hn |>.elim
    | succ m => simp [repeats,ne]

theorem pad_weight (n) (p : Option I.Guard) :
    I.label ((I.fill n).pad p)=I.guardVal p := by
  unfold fill
  dsimp only
  rw [repeats_mul I.label I.nil I.app]
  cases p with
  | none => simp [I.nil,guardVal]
  | some g =>
    change I.label g.property.1.choose ^ n.factorial=g.val
    rw [g.property.1.choose_spec]
    have power (m : ℕ) : g.val^(m+1)=g.val := by
      induction m with
      | zero => exact pow_one _
      | succ m ih => rw [pow_succ _ (m+1),ih,g.property.2.1]
    simpa only [Nat.sub_add_cancel (Nat.factorial_pos n)] using power (n.factorial-1)

theorem path_weight (n) {w : List I.Block} (s t : Option I.Guard) :
    I.label ((I.fill n).decode s t w)=I.guardVal s * I.total w * I.guardVal t := by
  have hb (b : I.Block) : I.label ((I.fill n).block b) = I.weight b := by
    rw [Pads.block,I.app,I.app,pad_weight,pad_weight]
    exact congrArg (fun m => I.guardVal b.1*m*b.2.2.val) b.2.1.property.choose_spec
  have hw : I.label (w.flatMap (I.fill n).block)=I.total w := by
    induction w with
    | nil => exact I.nil
    | cons b w ih =>
      rw [List.flatMap_cons,I.app,hb,ih]
      simp [total]
  rw [Pads.decode,Pads.pre,I.app,I.app,pad_weight,pad_weight,hw]

theorem absorb_end {w : List I.Block} {s t} (h : path s t w) :
    I.guardVal s * I.total w * I.guardVal t = I.guardVal s * I.total w := by
  induction w using List.reverseRecOn with
  | nil =>
    rw [path] at h
    subst t
    simp only [total,List.map_nil,List.prod_nil,mul_one]
    cases s with
    | none => exact one_mul _
    | some g => exact g.property.2.1
  | append_singleton w b _ =>
    rw [path_mark,path] at h
    rw [← h.2]
    simp only [total,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,weight,guardVal,mul_assoc,b.2.2.property.2.1]

end Input
end Free
end Covering
