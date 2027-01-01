module

public import Covering.Guard

@[expose] public section
open Set
namespace Covering
namespace Free
namespace Input

variable {A M : Type} [Monoid M] [Fintype M] (I : Input A M)

abbrev State := Short A (Fintype.card M) × Option I.Guard × I.Piece

def start : I.State := (⟨[],Nat.zero_le _⟩,none,I.unitPiece)

noncomputable def pick (u : List A) : Option I.Guard := by
  classical
  exact if h : ∃ e : I.Guard, I.label u * e.val=I.label u then some h.choose else none

theorem picked (u : List A) {e} (h : I.pick u=some e) : I.label u*e.val=I.label u := by
  unfold pick at h
  split at h
  · rename_i k
    obtain rfl := Option.some.inj h
    exact k.choose_spec
  contradiction

def nextWindow (s : I.State) (a : A) : Short A (Fintype.card M) :=
  ⟨window _ (s.1.val++[a]),window_bound _ _⟩

noncomputable def scanner : Reader A I.Block I.State where
  step s a :=
    let t := I.nextWindow s a
    (t, match I.pick t.val with
      | none => (s.2.1,I.addPiece s.2.2 a)
      | some e => (some e,I.unitPiece))
  emit s a := (I.pick (I.nextWindow s a).val).map fun e => (s.2.1,I.addPiece s.2.2 a,e)

theorem scanner_window (s : I.State) (w : List A) :
    (I.scanner.run s w).1.val = window (Fintype.card M) (s.1.val++w) := by
  induction w using List.reverseRecOn with
  | nil =>
    change s.1.val = _
    rw [List.append_nil,window,Nat.sub_eq_zero_of_le s.1.property,List.drop_zero]
  | append_singleton w a ih =>
    rw [Reader.run_app]
    change window _ ((I.scanner.run s w).1.val ++ [a]) = _
    rw [ih,window_app,List.append_assoc]

theorem next_eq (s : I.State) (u : List A) (a : A) :
    (I.nextWindow (I.scanner.run s u) a).val =
      window (Fintype.card M) (s.1.val++(u++[a])) := by
  simp only [nextWindow,scanner_window,window_app,List.append_assoc]

theorem synchronize (s t : I.State) (e : s.1.val=t.1.val) (w : List A)
    (hw : w.length=Fintype.card M) : I.scanner.run s w = I.scanner.run t w := by
  obtain ⟨u,a,v,rfl,g,h⟩ := I.has_cut w hw
  have eq : I.nextWindow (I.scanner.run s u) a=I.nextWindow (I.scanner.run t u) a :=
    Subtype.ext (by rw [next_eq,next_eq,e])
  have ex : ∃ p, I.pick (I.nextWindow (I.scanner.run t u) a).val=some p := by
    rw [next_eq]
    have ht : (t.1.val++(u++[a])).length-Fintype.card M ≤ t.1.val.length := by
      simp only [List.length_append,List.length_cons,List.length_nil] at *
      omega
    rw [window,List.drop_append_of_le_length ht]
    unfold pick
    have hx (z : List A) : ∃ e : I.Guard, I.label (z++(u++[a]))*e.val=I.label (z++(u++[a])) :=
      ⟨g,by rw [I.app,mul_assoc,h]⟩
    rw [dite_eq_left (hx _)]
    exact ⟨_,rfl⟩
  obtain ⟨p,hp⟩ := ex
  rw [Reader.run_app,Reader.run_app]
  change I.scanner.run (I.scanner.step _ _) v = I.scanner.run (I.scanner.step _ _) v
  generalize I.scanner.run s u = s₁ at eq ⊢
  generalize I.scanner.run t u = t₁ at eq hp ⊢
  simp only [scanner,eq,hp]

theorem reset (s t : I.State) (w : List A)
    (h : w.length=Fintype.card M+Fintype.card M) : I.scanner.run s w=I.scanner.run t w := by
  let n := Fintype.card M
  let u := w.take n
  let v := w.drop n
  have len : n ≤ u.length := by simp [u,n,h]
  have len' : v.length=n := by simp [v,n,h]
  rw [← List.take_append_drop n w,Reader.run_app,Reader.run_app]
  exact I.synchronize _ _ (by rw [scanner_window,scanner_window,window_long _ _ u len,window_long _ _ u len]) v len'

theorem scanner_local [Finite A] : I.scanner.Local := local_reader _ _ I.reset

theorem scan_spec (w : List A) :
    path none (I.scanner.run I.start w).2.1 (I.scanner.out I.start w) ∧
    I.total (I.scanner.out I.start w) * (I.scanner.run I.start w).2.2.val = I.label w ∧
    I.total (I.scanner.out I.start w) * I.guardVal (I.scanner.run I.start w).2.1 =
      I.total (I.scanner.out I.start w) := by
  induction w using List.reverseRecOn with
  | nil =>
    change none = (none : Option I.Guard) ∧ (1 : M)*1=I.label [] ∧ (1 : M)*1=1
    simp [I.nil]
  | append_singleton w a ih =>
    obtain ⟨hp,hm,hg⟩ := ih
    let s := I.scanner.run I.start w
    let l := I.scanner.out I.start w
    have he : I.total l * (I.addPiece s.2.2 a).val=I.label (w++[a]) := by
      rw [I.app,← hm,mul_assoc]
      rfl
    rw [Reader.run_app,Reader.out_app]
    change path none (I.scanner.step s a).2.1 (l++((I.scanner.emit s a).toList++[])) ∧
      I.total (l++((I.scanner.emit s a).toList++[])) * (I.scanner.step s a).2.2.val = _ ∧
      I.total (l++((I.scanner.emit s a).toList++[])) * I.guardVal (I.scanner.step s a).2.1 =
      I.total (l++((I.scanner.emit s a).toList++[]))
    cases h : I.pick (I.nextWindow s a).val with
    | none =>
      simp only [scanner,h,Option.map_none,Option.toList_none,List.append_nil]
      exact ⟨hp,he,hg⟩
    | some p =>
      have fixed : I.label (w++[a])*p.val=I.label (w++[a]) := by
        have k := I.picked _ h
        unfold s at k
        rw [next_eq] at k
        change I.label (window (Fintype.card M) (w++[a]))*p.val=I.label (window (Fintype.card M) (w++[a])) at k
        let u := (w++[a]).take ((w++[a]).length-Fintype.card M)
        have eq : u++window (Fintype.card M) (w++[a])=w++[a] := List.take_append_drop _ _
        exact (congrArg (fun m => m*p.val)
          (show I.label (w++[a])=I.label u*I.label (window (Fintype.card M) (w++[a])) by
            rw [← I.app,eq])).trans (by rw [mul_assoc,k,← I.app,eq])
      have em : I.total (l++[(s.2.1,I.addPiece s.2.2 a,p)]) = I.label (w++[a]) := by
        simp only [total,List.map_append,List.prod_append,List.map_singleton,List.prod_singleton]
        change I.total l * (I.guardVal s.2.1 * (I.addPiece s.2.2 a).val * p.val) = _
        change I.total l * I.guardVal s.2.1 = _ at hg
        rw [← mul_assoc,← mul_assoc,hg,he,fixed]
      simp only [scanner,h,Option.map_some,Option.toList_some,List.append_nil]
      refine ⟨path_mark.mpr ⟨hp,rfl⟩,?_,?_⟩
      · rw [em]
        exact mul_one _
      rw [em]
      exact fixed

end Input
end Free
end Covering
