module

public import Covering.GridRequests

@[expose] public section
open Set
namespace Covering
namespace Grid
open Free Presentation Dictionary

variable {A M : Type} [Monoid M] [Finite M] [Finite A] (I : Input A M) (b : Basis)
  (n j : ℕ) (x : Word A)

/-- The cap at the current index plays no role in this comparison.
In particular the auxiliary grid need not be sufficient. -/
theorem upper_caps (β : Sizes) :
    ∃ H : ℕ, ∀ w c, c ≤ β → ∀ a : Col (sorts M w c n),
      (eval I b w c n (j+1)).holds x a → ∀ i ≥ H,
      bothStages ((eval I b w c n (j+1)).F a.tag) (piAt I b w c n j)
        i x a.data (piAt I b w c n j x) := by
  obtain ⟨H,h⟩ := fixed_caps I b β n j x
  refine ⟨H,?_⟩
  intro w c q a m i hi
  let f := link M (le_refl w) q n
  have k := (lift_truth I b le_rfl q _ _ x a).mp m
  have r := h w (f.grade a.tag) (f.up a.data) k i hi
  exact (Link.stages_image _ (all_related I b le_rfl q n (j+1))
    (K := w n) le_rfl a.tag i x a.data _).mpr
      ⟨_,_,r,(f.inv _).ge,(profile_restrict I b (le_refl w) q n j x).le⟩

theorem stack (w d : Sizes) (r : Req M n) (l : List (Tree (Req M n)))
    (root : supported I b w d n (j+1) x r)
    (kids : ∀ t ∈ l, branch I b w d n j x t)
    (i : Fin (d n+1)) (big : Nat.card (Piece M d n w) ≤ i.val) :
    supported I b w d (n+1) j x (linked i.val r l) := by
  obtain ⟨a,h,k⟩ := root
  refine ⟨_,all_attachments I b w d n j x a h i big,?_⟩
  erw [serves]
  exact ⟨rfl,k,kids⟩

/-- Lemma 7.1. Only the cap at the added coordinate must be sufficient.
The threshold is selected even before the widths and all the actual caps. -/
theorem uniform_grade (β : Sizes) :
    ∃ H : ℕ, ∀ w d, Nat.card (Piece M d n w) ≤ d n →
      ∀ (r : Req M n) (l : List (Tree (Req M n))),
      within β n r → (∀ t ∈ l, everywhere (within β n) t) →
      supported I b w d n (j+1) x r → (∀ t ∈ l, branch I b w d n j x t) →
      ∀ i, min (d n) H ≤ i → i ≤ d n →
        supported I b w d (n+1) j x (linked i r l) := by
  obtain ⟨H,bound⟩ := upper_caps I b n j x β
  refine ⟨H,?_⟩
  intro w d big r l ok good root kids i hi le
  let index : Fin (d n+1) := ⟨i,Nat.lt_succ_of_le le⟩
  rcases le_total (d n) H with low|high
  · rw [min_eq_left low] at hi
    exact stack I b n j x w d r l root kids index (big.trans hi)
  rw [min_eq_right high] at hi
  let c : Sizes := β ⊓ d
  have q : c ≤ d := inf_le_right
  have low : c ≤ β := inf_le_left
  have fit : ∀ k, min (β k) (d k) ≤ c k := fun _ => le_rfl
  let f := link M (le_refl w) q n
  let U := eval I b w c n (j+1)
  let V := eval I b w d n (j+1)
  obtain ⟨a,ha,m⟩ := root
  obtain ⟨z,e,k⟩ := narrow_req β q fit _ _ a ok m
  have hz : U.holds x z := (lift_truth I b le_rfl q n (j+1) x z).mpr (V.lower ha e)
  have stage := bound w c low z hz i hi
  have images := (Link.stages_image (positive b A j).compare (all_related I b (le_refl w) q n (j+1))
    (le_refl (w n)) z.tag i x z.data _).mp stage
  obtain ⟨a',E,real,gt,ge⟩ := images
  have lifted := both_down (V.F (f.grade z.tag)) (piAt I b w d n j) i real
    ((f.adj _ _).mpr gt) ((f.adjD le_rfl _ _).mpr ge)
  have claim (t) (ht : t ∈ l) : allowed (serves w c n) (piAt I b w c n j x) t := by
    rw [profile_restrict I b (le_refl w) q n j x]
    exact f.narrow _ _ _ (narrow_req β q fit n) (good t ht) (kids t ht)
  refine ⟨_,(V.step_iff _ (all_laws b j) _ index _ _ _).mpr lifted,?_⟩
  erw [serves]
  exact ⟨rfl,raise_req q n z r k,fun t ht => f.widen _ _ (raise_req q n) (claim t ht)⟩

end Grid
end Covering
