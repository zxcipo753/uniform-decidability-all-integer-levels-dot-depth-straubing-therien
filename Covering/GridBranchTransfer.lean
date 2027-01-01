module

public import Covering.GridChanges

@[expose] public section
open Set Topology
namespace Covering
namespace Grid
open Free Classes Representatives

variable {A M : Type} [Finite A] [Monoid M] [Finite M]
variable (I : Input A M) (b : Basis) (n j t B : ℕ)

def transports (x y : Word A) (N : ℕ) :=
  ∀ w c, sufficient M w c n → ∀ r, limited t B n r → supported I b w c n j x r →
    ∃ s, move t n s r ∧ within (cap N) n s ∧ supported I b w c n j y s

def transfers := ∀ y : Word A, ∃ (U : Set (Word A)) (N : ℕ), IsOpen U ∧ y ∈ U ∧
  ∀ x ∈ U, transports I b n j t B x y N

def shifts (x y : Word A) (N : ℕ) :=
  ∀ w c, sufficient M w c n → ∀ r, everywhere (limited t B n) r →
    branch I b w c n j x r →
      ∃ s, Sync (move t n) s r ∧ everywhere (within (cap N) n) s ∧ branch I b w c n j y s

theorem shifts_raise (x y : Word A) (L N : ℕ) (le : L ≤ N)
    (k : shifts I b n j t B x y L) : shifts I b n j t B x y N := by
  intro w c ok r h m
  obtain ⟨s,p,d,g⟩ := k w c ok r h m
  exact ⟨s,p,all_mono (full_raise le _) d,g⟩

theorem branch_transfer (ih : transfers I b n (j+1) t B) (y : Word A) :
    ∃ (V : Set (Word A)) (N : ℕ), IsOpen V ∧ y ∈ V ∧ ∀ x ∈ V, shifts I b n j t B x y N := by
  classical
  let T := positive b A j
  let m := transports I b n (j+1) t B
  have mono : ∀ x y k l, k ≤ l → m x y k → m x y l := by
    intro x y k l le d w c ok r fit h
    obtain ⟨s,g,e,f⟩ := d w c ok r fit h
    exact ⟨s,g,full_raise le _ _ e,f⟩
  choose O N nh change using Classes.uniform T m mono ih
  obtain ⟨F,V,f,_,op,hv,rep⟩ := compact_representatives O (Classes.closed T) nh (point T y)
  let D := f.toFinset.sup N
  refine ⟨point T ⁻¹' V,D,op.preimage (cont T),hv,?_⟩
  intro x hx w c ok r fit br
  obtain ⟨u,sz,h,k⟩ := (branch_classes I b w c n j ok x r).mp br
  obtain ⟨v,e,g,z⟩ := relabel _ _ _ (rep _ hx u h)
  let a := atVertex I b w c n j
  let p (r : Req M n) (d : Space T) := ∃ q, a r q ∧ d ∈ F ∧ q ∈ O d
  have hit := Weak.compose (p := p) (r := a)
    (s := fun q d => (replacement O F).allows d q) (fun l i => ⟨_,l,i⟩) k z
  have lift (r d) (lim : limited t B n r) (hk : p r d) :
      ∃ s, move t n s r ∧ within (cap D) n s ∧ a s d := by
    obtain ⟨q,⟨wrd,eq,sup⟩,hf,hq⟩ := hk
    obtain ⟨w',eq',tr⟩ := change d wrd (eq ▸ hq)
    have le : N d ≤ D := Finset.le_sup (f := N) (f.mem_toFinset.mpr hf)
    obtain ⟨s,hs,sm,su⟩ := tr w c ok r lim sup
    exact ⟨s,hs,full_raise le _ _ sm,w',eq',su⟩
  obtain ⟨s,hs,sm,su⟩ := weak_change _ _ _ _ _ lift hit fit
  exact ⟨s,hs,sm,(branch_classes I b w c n j ok y s).mpr ⟨v,e.trans_le sz,g,su⟩⟩

end Grid
end Covering
