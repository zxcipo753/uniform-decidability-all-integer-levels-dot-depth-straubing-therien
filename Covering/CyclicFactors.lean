module

public import Covering.CyclicRead

@[expose] public section
open Set Filter Topology
namespace Covering
namespace Cyclic
open Grid Free
noncomputable section

variable {M : Type} {n k : ℕ} {w c : Sizes}
variable [Monoid M] [Finite M]

theorem split_lang {E F G : D (sorts M w c n) (w n)}
    (ih : ∀ a b d : C M w c n, times a b d → ∀ x, serves w c n a x →
      ∃ y z, mulR n x y z ∧ serves w c n b y ∧ serves w c n d z)
    (h : E ≤ F*G) (t) (ht : t ∈ lang w c n E) :
    ∃ u ∈ lang w c n F, ∃ v ∈ lang w c n G, mult n t u v := by
  obtain ⟨a,ha,m⟩ := allowed_mono h ht
  rw [exact_product] at ha
  obtain ⟨b,hb,d,hd,g⟩ := ha
  obtain ⟨u,v,p,x,y⟩ := split_weak ih m g
  exact ⟨u,⟨b,hb,x⟩,v,⟨d,hd,y⟩,p⟩

theorem split_serves (n) (a b d : C M w c n) (h : times a b d) (x)
    (m : serves w c n a x) :
    ∃ y z, mulR n x y z ∧ serves w c n b y ∧ serves w c n d z := by
  induction n with
  | zero => exact ⟨b.data,d.data,(Eq.symm m).trans h.2.2,rfl,rfl⟩
  | succ n ih =>
    rw [serves] at m
    have p : times (trim a) (trim b) (trim d) :=
      ⟨congrArg Prod.fst h.1,congrArg Prod.fst h.2.1,h.2.2.1⟩
    obtain ⟨y,z,q,s,t⟩ := ih _ _ _ p _ m.2.1
    obtain ⟨u,v,e,f,g⟩ := split_list (l := x.2.kids) (p := mult n)
      (f := fun t => t ∈ lang w c n b.data.2) (g := fun t => t ∈ lang w c n d.data.2)
      (fun t ht => by
        obtain ⟨u,hu,v,hv,h⟩ := split_lang (w := w) (c := c) ih h.2.2.2 _ (m.2.2 t ht)
        exact ⟨u,v,h,hu,hv⟩)
    have ok : mult n x.2 (.node y u) (.node z v) := by
      let x2 : Br M n := x.2
      have hnode : Tree.node x2.root x2.kids = x2 := by cases x2; rfl
      change mult n x2 (.node y u) (.node z v)
      exact hnode ▸ aligned_node (show mulR n x2.root y z from q)
        (show alignedList (mult n) x2.kids u v from e)
    exact ⟨linked x.1 y u,linked x.1 z v,⟨rfl,rfl,ok⟩,
      ⟨by rw [← h.1]; exact m.1,s,f⟩,⟨by rw [← h.2.1]; exact m.1,t,g⟩⟩

theorem row_factor (a b d : C M w c n) (h : times a b d) :
    factor n (row w c n a) (row w c n b) (row w c n d) := by
  induction n with
  | zero => exact ⟨h.2.2,fun _ e => False.elim (Nat.not_lt_zero _ e)⟩
  | succ n ih =>
    have p := ih (trim a) (trim b) (trim d)
      ⟨congrArg Prod.fst h.1,congrArg Prod.fst h.2.1,h.2.2.1⟩
    refine ⟨p.1,?_⟩
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with k|rfl
    · rw [(row_prev a k).2,(row_prev b k).2,(row_prev d k).2]
      exact p.2 _ k
    rw [row_l,row_l,row_l]
    exact split_lang (split_serves i) h.2.2.2

theorem row_idem (a : C M w c n) (h : a.data*a.data=a.data) :
    factor n (row w c n a) (row w c n a) (row w c n a) :=
  row_factor a a a ⟨rfl,rfl,h.ge⟩

omit [Monoid M] [Finite M] in
theorem large_le {X : Type} {f : X → ℕ} {p : X → Prop} (B : ℕ) (t : Tree X)
    (h : ∀ x, f x ≤ B ↔ p x) : largest f t ≤ B ↔ everywhere p t := by
  apply Tree.pieces_induction (P := fun s => largest f s ≤ B ↔ everywhere p s) t
  intro a l _ ih
  rw [largest_node,peak_id,max_le_iff,h,peak_le,everywhere_node]
  exact and_congr_right fun _ => forall_congr' fun u => forall_congr' fun hu => ih u hu

omit [Monoid M] [Finite M] in
theorem high_bound (i B n) (r : Req M n) : high i n r ≤ B ↔ atMost i B n r := by
  induction n with
  | zero => exact iff_of_true (Nat.zero_le _) trivial
  | succ n ih =>
    rw [high_succ,atMost]
    let r2 : Br M n := r.2
    change (if i = n then r.1 else largest (high i n) r2) ≤ B ↔
      ((i = n → r.1 ≤ B) ∧ everywhere (atMost i B n) r2)
    split
    · subst i
      have h := (large_le B r2 ih).mpr (show everywhere (atMost n B n) r2 by
        have all (u : Br M n) : everywhere (atMost n B n) u := by
          apply Tree.pieces_induction (P := everywhere (atMost n B n)) u
          intro a l _ e
          rw [everywhere_node]
          exact ⟨at_absent le_rfl a,e⟩
        exact all _)
      exact ⟨fun e => ⟨fun _ => e,(large_le B r2 ih).mp h⟩,fun e => e.1 rfl⟩
    next e =>
      simp only [e,false_implies,true_and]
      exact large_le B r2 ih

omit [Monoid M] [Finite M] in
theorem keep_high {t i} (lt : i < t) (n) (a b : Req M n) (h : keep t n a b) :
    high i n a=high i n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [high_succ,high_succ]
    split
    · next e => subst i; exact h.1 lt
    have aux {u v : Br M n} (e : Sync (keep t n) u v) :
        largest (high i n) u = largest (high i n) v := by
      induction e with
      | node m l _ ind =>
        rw [largest_node,largest_node,peak_id,peak_id,ih _ _ m,peak_eq (a := Prod.fst) (b := Prod.snd) ind]
    exact aux h.2

omit [Monoid M] [Finite M] in
theorem safe_change (n) (a b : Req M n) (h : safe n a b) : change n a b := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [safe] at h
    refine ⟨sync_mono ih h.1,?_⟩
    rcases h.2 with e|⟨i,lt,B,k,m,p⟩
    · exact .inl e
    refine .inr ⟨⟨i,lt⟩,?_,lt_of_le_of_lt ((large_le B a.2 (high_bound i B n)).mpr m)
      (lt_of_not_ge (mt (large_le B b.2 (high_bound i B n)).mp p))⟩
    intro j hj
    have aux {u v : Br M n} (e : Sync (keep i n) u v) :
        largest (high j.val n) u = largest (high j.val n) v := by
      induction e with
      | node m l _ ind =>
        rw [largest_node,largest_node,peak_id,peak_id,keep_high (i := j.val) hj _ _ _ m,peak_eq (a := Prod.fst) (b := Prod.snd) ind]
    exact aux k

omit [Monoid M] [Finite M] in
theorem moved_join {l g} {D : Br M k} {a z}
    (m : moved (k+2) (joinedRoot (k+1) (g,D)) l a z) : joinAt k D l a z := by
  induction l with
  | zero => exact ⟨g,m⟩
  | succ l ih =>
    exact ⟨ih m.1,m.2.imp (fun _ _ h => sync_mono (safe_change _) h)⟩

end
end Cyclic
end Covering
