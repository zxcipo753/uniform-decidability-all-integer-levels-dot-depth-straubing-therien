module

public import Covering.Scan

@[expose] public section
open Set Filter
namespace Covering
namespace Free

variable {A G P : Type}

def repeats (v : List A) : ℕ → List A
  | 0 => []
  | n+1 => repeats v n ++ v

theorem repeats_mul {M : Type} [Monoid M] (f : List A → M) (hn : f []=1)
    (hm : ∀ u v, f (u++v)=f u*f v) (v : List A) (n) :
    f (repeats v n)=f v ^ n := by
  induction n with
  | zero => simp [repeats,hn]
  | succ n ih => rw [repeats,hm,ih,pow_succ]

def Regular (U : Set (List A)) := ∃ D : Machine A, D.lang = U

theorem regular_poly [DecidableEq A] {C : LanguageFamily A} (h : ∀ U ∈ C, Regular U)
    {V} (k : Polynomial C V) : Regular V := by
  induction k with
  | empty => exact ⟨_,Machine.nothing⟩
  | base e => exact h _ e
  | union _ _ a b =>
    obtain ⟨D,rfl⟩ := a
    obtain ⟨E,rfl⟩ := b
    exact ⟨_,D.join_lang E⟩
  | mark i _ _ a b =>
    obtain ⟨D,rfl⟩ := a
    obtain ⟨E,rfl⟩ := b
    exact ⟨_,D.bridge_lang E i⟩

theorem regular_alg {C : LanguageFamily A} (h : ∀ U ∈ C, Regular U)
    {V} (k : Algebra C V) : Regular V := by
  induction k with
  | top => exact ⟨_,Machine.universal⟩
  | base e => exact h _ e
  | inter _ _ a b =>
    obtain ⟨D,rfl⟩ := a
    obtain ⟨E,rfl⟩ := b
    exact ⟨_,D.meet_lang E⟩
  | compl _ a =>
    obtain ⟨D,rfl⟩ := a
    exact ⟨_,D.neg_lang⟩

def emptyWord (A : Type) : Machine A where
  Q := Bool
  start := true
  step _ _ := false
  final b := b

theorem empty_word_lang : (emptyWord A).lang = {[]} := by
  ext w
  induction w using List.reverseRecOn with
  | nil => exact iff_of_true rfl rfl
  | append_singleton u a _ =>
    change (emptyWord A).final ((emptyWord A).run (u++[a]))=true ↔ u++[a]=[]
    rw [Machine.snoc]
    simp [emptyWord]

theorem regular_dd (k) : ∀ U ∈ dotDepth A k, Regular U := by
  classical
  induction k with
  | zero =>
    simp only [dotDepth_zero]
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨_,Machine.nothing⟩
    · exact ⟨_,empty_word_lang⟩
    · exact ⟨_,((emptyWord A).neg_lang).trans (congrArg (·ᶜ) empty_word_lang)⟩
    exact ⟨_,Machine.universal⟩
  | succ k ih =>
    exact fun _ h => regular_alg (C := {V | Polynomial (dotDepth A k) V})
      (fun _ e => regular_poly ih e) h

def stableGap (U : Set (List A)) (p : List A) :=
  ∀ x y, x++p++p++y ∈ U ↔ x++p++y ∈ U

theorem stable_eventually [Fintype A] {U : Set (List A)} (h : Regular U) (p : List A) :
    ∀ᶠ n : ℕ in atTop, stableGap U (repeats p n.factorial) := by
  obtain ⟨D,rfl⟩ := h
  obtain ⟨e,he,k⟩ := finite_power (D.morphism p)
  filter_upwards [k] with n hn
  intro x y
  rw [List.append_assoc x]
  apply (D.morphism_eq _ _).mp
  rw [D.morphism_mul,repeats_mul D.morphism rfl D.morphism_mul,hn,he]

def CutsAt (w : List A) (a : A) := {p : List A × List A // w=p.1++a::p.2}

instance [Finite A] (w : List A) (a : A) : Finite (CutsAt w a) := by
  let s := {v : List A | v.length ≤ w.length ∧ ∀ i ∈ v, i ∈ (univ : Set A)}
  have f : s.Finite := finite_lists _ finite_univ _
  apply ((f.prod f).subset (t := {p : List A × List A | w=p.1++a::p.2}) ?_).to_subtype
  rintro ⟨u,v⟩ e
  change w=u++a::v at e
  change u ∈ s ∧ v ∈ s
  simp [s,e]
  omega

theorem locate_cut {x y u v : List A} {a} (h : x++y=u++a::v) :
    (∃ r, x=u++a::r ∧ v=r++y) ∨ (∃ l, u=x++l ∧ y=l++a::v) := by
  rcases List.append_eq_append_iff.mp h with ⟨l,e,k⟩|⟨r,e,k⟩
  · exact Or.inr ⟨l,e,k⟩
  cases r with
  | nil => exact Or.inr ⟨[],by simp [e],k.symm⟩
  | cons b r =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj k
    exact Or.inl ⟨r,e,rfl⟩

theorem flat_cut {B : Type} (f : B → List A) {u v : List A} {w : List B} {a}
    (h : w.flatMap f=u++a::v) :
    ∃ l b r, w=l++b::r ∧ ∃ i j, f b=i++a::j ∧ u=l.flatMap f++i ∧ v=j++r.flatMap f := by
  induction w generalizing u with
  | nil => simp at h
  | cons b w ih =>
    rw [List.flatMap_cons] at h
    rcases locate_cut h with ⟨j,e,k⟩|⟨l,e,k⟩
    · exact ⟨[],b,w,rfl,u,j,e,rfl,k⟩
    obtain ⟨l',c,r,rfl,i,j,g,h',k'⟩ := ih k
    exact ⟨b::l',c,r,rfl,i,j,g,by rw [e,h',List.flatMap_cons,List.append_assoc],k'⟩

structure Pads (A G P : Type) where
  pad : Option G → List A
  body : P → List A
  ne : ∀ g, pad (some g)≠[]

namespace Pads
variable (D : Pads A G P)

def block (b : Edge G P) := D.pad b.1 ++ D.body b.2.1 ++ D.pad (some b.2.2)
def pre (s : Option G) (w : List (Edge G P)) := D.pad s ++ w.flatMap D.block
def post (w : List (Edge G P)) (t : Option G) := w.flatMap D.block ++ D.pad t
def decode (s t : Option G) (w : List (Edge G P)) := D.pre s w ++ D.pad t

theorem prefix_pad {s t w} (h : path s t w) : ∃ z, D.post w t=D.pad s++z := by
  cases w with
  | nil => rw [path] at h; exact ⟨[],by simp [post,h]⟩
  | cons b w =>
    rw [path] at h
    exact ⟨D.body b.2.1++D.pad (some b.2.2)++D.post w t,by
      simp [post,block,h.1,List.append_assoc]⟩

theorem suffix_pad {s t w} (h : path s t w) : ∃ z, D.pre s w=z++D.pad t := by
  induction w using List.reverseRecOn with
  | nil => rw [path] at h; exact ⟨[],by simp [pre,h]⟩
  | append_singleton w b _ =>
    rw [path_mark,path] at h
    exact ⟨D.pre s w++D.pad b.1++D.body b.2.1,by
      simp [pre,block,h.2,List.append_assoc]⟩

def Copy (C : LanguageFamily (Edge G P)) (U : Set (List A)) :=
  ∀ s t x y, ∃ V ∈ C, ∀ w, path s t w → (w ∈ V ↔ x++D.decode s t w++y ∈ U)

end Pads
end Free
end Covering
