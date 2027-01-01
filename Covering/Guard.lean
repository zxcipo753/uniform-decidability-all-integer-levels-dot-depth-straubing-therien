module

public import Covering.Suffix
public import Mathlib.Data.Fintype.Pigeonhole

@[expose] public section
open Set
namespace Covering
namespace Free

abbrev Edge (G P : Type) := Option G × P × G

variable {G P : Type}

def path (s t : Option G) : List (Edge G P) → Prop
  | [] => s=t
  | b::w => s=b.1 ∧ path (some b.2.2) t w

theorem path_app {s t : Option G} {u v : List (Edge G P)} :
    path s t (u++v) ↔ ∃ r, path s r u ∧ path r t v := by
  induction u generalizing s with
  | nil => simp [path]
  | cons a u ih =>
    simp only [List.cons_append,path,ih]
    exact ⟨fun ⟨h,r,g,k⟩ => ⟨r,⟨h,g⟩,k⟩,fun ⟨r,⟨h,g⟩,k⟩ => ⟨h,r,g,k⟩⟩

theorem path_mark {s t : Option G} {u v : List (Edge G P)} {b} :
    path s t (u++b::v) ↔ path s b.1 u ∧ path (some b.2.2) t v := by
  rw [path_app]
  simp [path]

theorem path_none {s : Option G} {w : List (Edge G P)} (h : path s none w) :
    s=none ∧ w=[] := by
  induction w generalizing s with
  | nil => exact ⟨h,rfl⟩
  | cons b w ih =>
    rw [path] at h
    have := (ih h.2).1
    contradiction

namespace Input
variable {A M : Type} [Monoid M] [Fintype M] [DecidableEq M] [Fintype A] (I : Input A M)

abbrev Piece := {m : M // m ∈ range I.label}
abbrev Guard := {m : M // m ∈ range I.label ∧ m*m=m ∧ m≠1}
abbrev Block := Edge I.Guard I.Piece

instance : DecidablePred (fun m => m ∈ range I.label) := fun m =>
  let r : Finset M := (I.machine 1).reach (Fintype.card (I.machine 1).Q)
  decidable_of_iff (m ∈ r) (by
    constructor
    · intro h
      obtain ⟨w,hw⟩ := (I.machine 1).reach_sound _ h
      exact ⟨w,(I.machine_run _ _).symm.trans hw⟩
    rintro ⟨w,rfl⟩
    rw [← I.machine_run 1 w]
    exact (I.machine 1).reach_complete w)

instance : DecidablePred (fun m => m ∈ range I.label ∧ m*m=m ∧ m≠1) :=
  fun _ => by infer_instance

def unitPiece : I.Piece := ⟨1,[],I.nil⟩
def addPiece (m : I.Piece) (a : A) : I.Piece :=
  ⟨m.val * I.label [a],by
    obtain ⟨w,hw⟩ := m.property
    exact ⟨w++[a],by rw [I.app,hw]⟩⟩

def guardVal : Option I.Guard → M
  | none => 1
  | some e => e.val

def weight (b : I.Block) := I.guardVal b.1*b.2.1.val*b.2.2.val

def total (w : List I.Block) := (w.map I.weight).prod

omit [Fintype M] [DecidableEq M] [Fintype A] in
theorem nonunit (w : List A) (hw : w≠[]) : I.label w ≠ 1 := by
  intro h
  have e := I.correct w
  rw [h,← I.nil,I.correct] at e
  cases w with
  | nil => contradiction
  | cons a w =>
    have ha : a ∈ {b | b ∈ ([] : List A)} := by rw [e]; exact List.mem_cons_self
    exact List.not_mem_nil ha

omit [DecidableEq M] [Fintype A] in
theorem loop_guard {w v : List A} (ne : v≠[]) (h : I.label w=I.label (w++v)) :
    ∃ e : I.Guard, I.label w * e.val = I.label w := by
  obtain ⟨e,he,ev⟩ := finite_power (I.label v)
  obtain ⟨n,hn⟩ := ev.exists
  have rep (k : ℕ) : ∃ u, I.label u=(I.label v)^(k+1) ∧ u≠[] := by
    induction k with
    | zero => exact ⟨v,by rw [pow_one],ne⟩
    | succ k ih =>
      obtain ⟨u,hu,_⟩ := ih
      exact ⟨u++v,by rw [I.app,hu,pow_succ _ (k+1)],by simp [ne]⟩
  obtain ⟨u,hu,unu⟩ := rep (n.factorial-1)
  rw [Nat.sub_add_cancel (Nat.factorial_pos _),hn] at hu
  refine ⟨⟨e,⟨u,hu⟩,he,hu ▸ I.nonunit u unu⟩,?_⟩
  change I.label w * e = _
  rw [← hn]
  rw [I.app] at h
  suffices ∀ k : ℕ, I.label w*I.label v^k=I.label w from this _
  intro k
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,← mul_assoc,ih,← h]

omit [DecidableEq M] [Fintype A] in
theorem has_cut (w : List A) (hw : w.length=Fintype.card M) :
    ∃ u a v, w=u++a::v ∧ ∃ e : I.Guard, I.label (u++[a])*e.val=I.label (u++[a]) := by
  let f (i : Fin (w.length+1)) := I.label (w.take i.val)
  obtain ⟨i,j,hij,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by rw [Fintype.card_fin,hw]; omega)
  have pick (l r : ℕ) (lt : l < r) (le : r ≤ w.length)
      (eq : I.label (w.take l)=I.label (w.take r)) :
      ∃ u a v, w=u++a::v ∧ ∃ e : I.Guard, I.label (u++[a])*e.val=I.label (u++[a]) := by
    let v := (w.drop l).take (r-l)
    have hv : v≠[] := by
      intro e
      have t := congrArg List.length e
      simp only [v,List.length_take,List.length_drop,List.length_nil] at t
      omega
    have hh : w.take l ++ v = w.take r := by
      unfold v
      rw [← List.take_add,Nat.add_sub_of_le lt.le]
    obtain ⟨e,he⟩ := I.loop_guard hv (eq.trans (congrArg I.label hh.symm))
    have hr : r-1 < w.length := by omega
    have k : w.take r = w.take (r-1) ++ [w[r-1]] := by
      rw [← List.take_succ_eq_append_getElem hr,show r-1+1=r by omega]
    refine ⟨w.take (r-1),w[r-1],w.drop r,?_,e,?_⟩
    · simpa only [k,List.append_assoc,List.singleton_append] using (List.take_append_drop r w).symm
    rw [← k,← eq,he]
  rcases lt_or_gt_of_ne hij with a|a
  · exact pick i j a (Nat.le_of_lt_succ j.isLt) h
  exact pick j i a (Nat.le_of_lt_succ i.isLt) h.symm

end Input
end Free
end Covering
