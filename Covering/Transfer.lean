module

public import Covering.Expand

@[expose] public section
open Set Filter
namespace Covering
namespace Free
variable {A J : Type}

theorem cover_index {B : LanguageFamily A} {K : Set (List A)} {L : J → Set (List A)}
    {I : Type} [Finite I] (F : I → Set (List A)) (h : ∀ i, F i ∈ B ∧ ∃ j, Disjoint (F i) (L j))
    (u : ∀ w ∈ K, ∃ i, w ∈ F i) : coversWords B K L := by
  classical
  refine ⟨(finite_range F).toFinset,?_,?_⟩
  · intro V hv
    obtain ⟨i,rfl⟩ := (finite_range F).mem_toFinset.mp hv
    exact h i
  intro w hw
  obtain ⟨i,hi⟩ := u w hw
  exact mem_iUnion₂.mpr ⟨_,(finite_range F).mem_toFinset.mpr ⟨i,rfl⟩,hi⟩

namespace Input
variable {M : Type} [Monoid M] [Fintype M] [Fintype A] [DecidableEq M]
  (I : Input A M)

abbrev Tail := Option I.Guard × I.Piece

def wellLang (r : I.Tail) (acc : M → Bool) :=
  {w : List I.Block | path none r.1 w ∧ acc (I.total w * r.2.val)=true}

set_option synthInstance.maxSize 16384
def wellMachine (r : I.Tail) (acc : M → Bool) : Machine I.Block where
  Q := Option (Option I.Guard) × M
  start := (some none,1)
  step q b := (if q.1=some b.1 then some (some b.2.2) else none,q.2*I.weight b)
  final q := decide (q.1=some r.1) && acc (q.2*r.2.val)

theorem well_lang (r : I.Tail) (acc : M → Bool) :
    (I.wellMachine r acc).lang = I.wellLang r acc := by
  let D := I.wellMachine r acc
  have run (w) : ((D.run w).2 : M)=I.total w ∧
      ∀ t, (D.run w).1=some t ↔ path none t w := by
    induction w using List.reverseRecOn with
    | nil =>
      refine ⟨rfl,fun t => ?_⟩
      exact Option.some.injEq _ _ |>.to_iff
    | append_singleton w b ih =>
      rw [Machine.snoc]
      constructor
      · change (D.run w).2 * I.weight b = _
        rw [ih.1]
        simp [total]
      intro t
      change (if (D.run w).1=some b.1 then some (some b.2.2) else none)=some t ↔ _
      rw [path_mark,path,← ih.2]
      split <;> simp_all only [Option.some.injEq,true_and,false_and,reduceCtorEq]
  ext w
  change (decide ((D.run w).1=some r.1) && acc ((D.run w).2*r.2.val))=true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,(run w).2,(run w).1]
  exact Iff.rfl

variable [Fintype J] [DecidableEq J] (acc : Option J → M → Bool)

omit [DecidableEq M] [Fintype J] [DecidableEq J] in
theorem to_well (k) (h : coversWords (dotDepth A k) (I.label ⁻¹' {x | acc none x=true})
    (fun j => I.label ⁻¹' {x | acc (some j) x=true})) (r : I.Tail) :
    coversWords (straubing I.Block k) (I.wellLang r (acc none))
      (fun j => I.wellLang r (acc (some j))) := by
  classical
  obtain ⟨F,hF,hc⟩ := h
  have ev : ∀ᶠ n in atTop, ∀ i : F, (I.fill n).Copy (straubing I.Block k) i.val := by
    apply eventually_all.mpr
    intro i
    apply Pads.copy_level I.fill _ _ _ (hF _ i.property).1
    intro p
    exact ⟨(match p with | none => [] | some g => g.property.1.choose),fun _ => rfl⟩
  obtain ⟨n,hn⟩ := ev.exists
  let y := r.2.property.choose
  let decode (w : List I.Block) := []++(I.fill n).decode none r.1 w++y
  have eq (w) (hw : path none r.1 w) : I.label (decode w) = I.total w*r.2.val := by
    unfold decode
    rw [List.nil_append,I.app,I.path_weight,I.absorb_end hw,guardVal,one_mul]
    exact congrArg (I.total w * ·) r.2.property.choose_spec
  choose L hL eL using fun i => hn i none r.1 [] y
  apply cover_index L
  · intro i
    obtain ⟨j,hj⟩ := (hF _ i.property).2
    refine ⟨hL i,j,disjoint_left.mpr ?_⟩
    intro w hw hv
    apply disjoint_left.mp hj ((eL i w hv.1).mp hw)
    change acc (some j) (I.label (decode w))=true
    rw [eq w hv.1]
    exact hv.2
  intro w hw
  have d : acc none (I.label (decode w))=true := (eq w hw.1).symm ▸ hw.2
  obtain ⟨V,hv,e⟩ := mem_iUnion₂.mp (hc (show decode w ∈ I.label ⁻¹' {x | acc none x=true} from d))
  exact ⟨⟨V,hv⟩,(eL ⟨V,hv⟩ _ hw.1).mpr e⟩

omit [DecidableEq M] [Fintype J] [DecidableEq J] in
theorem from_well (k) (hk : 0 < k)
    (h : ∀ r : I.Tail, coversWords (straubing I.Block k) (I.wellLang r (acc none))
      (fun j => I.wellLang r (acc (some j)))) :
    coversWords (dotDepth A k) (I.label ⁻¹' {x | acc none x=true})
      (fun j => I.label ⁻¹' {x | acc (some j) x=true}) := by
  classical
  unfold coversWords at h
  choose F hF hc using h
  let Z := Σ q : I.State, ↥(F q.2)
  let P (i : Z) := I.scanner.pull I.start i.1 i.2.val
  have good (q : I.State) (w : List A) (e : I.scanner.run I.start w=q)
      (i : Option J) (hw : acc i (I.label w)=true) :
      I.scanner.out I.start w ∈ I.wellLang q.2 (acc i) := by
    subst q
    exact ⟨(I.scan_spec w).1,by rw [(I.scan_spec w).2.1]; exact hw⟩
  apply cover_index P
  · intro i
    obtain ⟨p,j,hj⟩ := hF i.1.2 i.2.val i.2.property
    refine ⟨I.scanner.translate I.scanner_local k hk p _ _,j,disjoint_left.mpr ?_⟩
    intro w hw hv
    exact disjoint_left.mp hj hw.2 (good _ w hw.1 (some j) hv)
  intro w hw
  obtain ⟨U,hU,e⟩ := mem_iUnion₂.mp (hc _ (good _ w rfl none hw))
  exact ⟨⟨_,U,hU⟩,rfl,e⟩

def ddCheck : Bool :=
  decide (∀ r : I.Tail, Machine.stEngine (I.wellMachine r (acc none))
    (fun j => I.wellMachine r (acc (some j)))=true)

theorem dd_check_spec : I.ddCheck acc=true ↔
    coversWords (dotDepth A 3) (I.label ⁻¹' {x | acc none x=true})
      (fun j => I.label ⁻¹' {x | acc (some j) x=true}) := by
  have hg (r : I.Tail) := Machine.st_engine_correct (I.wellMachine r (acc none))
    (fun j => I.wellMachine r (acc (some j)))
  simp only [well_lang] at hg
  simp only [ddCheck,decide_eq_true_eq,hg]
  exact ⟨I.from_well acc 3 (by decide),I.to_well acc 3⟩

end Input
namespace Machine
variable [Fintype A] [DecidableEq A]

def ddEngine : CoverEngine A :=
  fun {J} _ _ K L =>
    let D := fun i : Option J => i.elim K L
    (simultaneous D).ddCheck (finalLabel D)

theorem dd_engine_correct : correctEngine (dotDepth A 3) ddEngine := by
  intro J _ _ K L
  let D := fun i : Option J => i.elim K L
  exact (simultaneous D).dd_check_spec (finalLabel D)

theorem dd_equations (K : Machine A) : K.equations ddEngine=true ↔
    (∀ e s t, e*e=e → K.Cpair (dotDepth A 3) e s → pairEquation e s t) ∧
    ∀ q r s t e f, e*e=e → f*f=f → K.Cset (dotDepth A 3) {q,r,s,t,e,f} →
      setEquation q r s t e f :=
  K.equations_spec dd_engine_correct

end Machine
end Free
end Covering
