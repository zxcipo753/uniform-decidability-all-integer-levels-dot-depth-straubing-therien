module

public import Covering.Certificate

@[expose] public section
open Set
namespace Covering
variable {B M X A : Type}

theorem align_trans {p q r : B → B → B → Prop}
    (step : ∀ a b c d e, p a b c → q b d e → r a d e)
    {a b c : Tree B} (h : Aligned p a b c) {d e : Tree B} (k : Aligned q b d e) :
    Aligned r a d e := by
  induction h generalizing d e with
  | node l hu fk ih =>
    clear fk
    generalize ht : Tree.node _ _ = t at k
    cases k with
    | node m hv _ =>
      obtain ⟨rfl,he⟩ := Tree.node.inj ht
      apply aligned_node (step _ _ _ _ _ hu hv)
      clear ht
      induction l generalizing m with
      | nil =>
        cases m <;> simp_all [alignedList]
      | cons x l ind =>
        cases m with
        | nil => simp at he
        | cons y m =>
          simp only [List.map_cons,List.cons.injEq] at he
          obtain ⟨e1,e2⟩ := he
          rename_i kids
          have first := ih x List.mem_cons_self (e1.symm ▸ kids y List.mem_cons_self)
          obtain ⟨s,h1,h2,h3,hs⟩ := ind
            (fun i hi => ih i (List.mem_cons_of_mem _ hi))
            m (fun i hi => kids i (List.mem_cons_of_mem _ hi)) e2
          refine ⟨(x.1,y.2.1,y.2.2)::s,by rw [List.map_cons,List.map_cons,h1],
            by rw [List.map_cons,List.map_cons,h2],by rw [List.map_cons,List.map_cons,h3],?_⟩
          rw [List.forall_mem_cons]
          exact ⟨first,hs⟩

variable [Monoid M]

def combine (U V W : Set (Color M)) :=
  U.Nonempty ∧ ∀ a ∈ U, ∃ b ∈ V, ∃ c ∈ W, Color.product a b c

theorem joined_iff {t u v : Template (Color M)} :
    Joined Color.product t u v ↔ Aligned combine t u v := by
  constructor
  · intro h
    induction h with
    | node l a b _ ih => exact .node l ⟨a,b⟩ ih
  intro h
  induction h with
  | node l a _ ih => exact .node l a.1 a.2 ih

theorem joined_down {t u v w : Template (Color M)}
    (h : Joined Color.product t u v)
    (k : Aligned (fun A B _ => dominates A B) w t t) :
    Joined Color.product w u v := by
  refine joined_iff.mpr (align_trans ?_ k (joined_iff.mp h))
  intro U V _ D E hi hj
  refine ⟨hi.1,?_⟩
  intro a ha
  obtain ⟨b,hb,e,g,i⟩ := hi.2 a ha
  obtain ⟨x,hx,y,hy,m,n,o,d⟩ := hj.2 b hb
  exact ⟨x,hx,y,hy,e.trans m,g.trans n,g.trans o,i.trans d⟩

theorem joined_nonempty {t u v : Template (Color M)}
    (h : Joined Color.product t u v) : everywhere Set.Nonempty t := by
  induction h with
  | node l hn _ _ ih =>
    rw [everywhere_node]
    refine ⟨hn,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact ih j hj

theorem times_valid {K} {L N : Lower M} (h : valid K L) : valid K (timesLower L N) := by
  constructor
  · rintro t ⟨_,hu,_,_,j⟩
    exact ⟨(joined_size j).1.le.trans (h.1 _ hu).1,joined_nonempty j⟩
  rintro t ⟨u,hu,v,hv,j⟩ w k
  exact ⟨u,hu,v,hv,joined_down j k⟩

theorem table_valid {atoms : Set M} {alph : M → Set A} {G : Frame X (Color M)}
    {K a L} (h : Table atoms alph G K a L) : valid K L := by
  induction h with
  | atom _ _ h _ => exact h
  | mul _ _ _ ih _ => exact times_valid ih
  | relax _ _ _ _ h _ _ => exact h
  | lower _ _ _ _ _ _ _ ih => exact times_valid (times_valid ih)
  | upper _ _ _ _ _ _ ih => exact ih

omit [Monoid M] in
theorem supports_weaken {a b : Color M} {v : Vertex M}
    (w : Color.below a b) (h : supports a v) : supports b v := by
  refine ⟨h.1.trans w.1,h.2.1.trans w.2.1,?_⟩
  intro t ht
  obtain ⟨S,hs,k⟩ := h.2.2 t ht
  exact ⟨S,w.2.2 hs,k⟩

end Covering
