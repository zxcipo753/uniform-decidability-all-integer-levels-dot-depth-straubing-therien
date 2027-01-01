module

public import Covering.Simulation

@[expose] public section
open Set
namespace Covering
namespace Setting
variable {A W M X : Type} [TopologicalSpace W] [Monoid W] [Monoid M]
variable (S : Setting A W M) [Fintype X] {G : Frame X (Color M)} {K N : ℕ}
variable (anti : ∀ i j, G.rel i j → G.rel j i → i=j)
    (cons : consistent G (Table S.atoms S.alph G K))
    (old : S.smaller G K N)
include anti cons old

theorem sandwich {ω : W → W} (power : S.Powers ω) {L Z : Lower M} {w : W} {n : ℕ}
    (hl : S.lowerGame L n (ω w)) (lt : n < N)
    (free : ∀ t ∈ Z, ∃ s, maps G s t)
    (alph : allColors Z (fun b => S.alph b.label=S.alph (S.μ w))) :
    S.lowerGame (timesLower (timesLower L Z) L) n (ω w*w) := by
  rintro t ⟨u,⟨i,hi,j,hj,hij⟩,k,hk,huk⟩
  rw [answers]
  intro r hr a ha d hd
  obtain ⟨u',k',hu',hk',j₁⟩ := joined_piece huk hr
  obtain ⟨i',j',hi',hj',j₂⟩ := joined_piece hij hu'
  obtain ⟨b,hb,c,hc,e,eb,ec,le⟩ := joined_label j₁ ha
  obtain ⟨f,hf,g,hg,e',ef,eg,le'⟩ := joined_label j₂ hb
  obtain ⟨x,hx,mx,ux,lx⟩ := S.answers_at (S.answers_sub (hl i hi) hi') hf (d := d)
    (by rwa [← ef,← eb])
  obtain ⟨z,hz,mz,uz,lz⟩ := S.answers_at (S.answers_sub (hl k hk) hk') hc (d := d)
    (by rwa [← ec])
  obtain ⟨s,hs⟩ := free j hj
  obtain ⟨p,_,_,hp⟩ := mapped_piece hs hj'
  obtain ⟨y,my,uy,ly⟩ := S.free_response anti cons old hp hg d (n-weight d a.level.val M)
    (by rw [← eg,← eb]; omega)
  have same : S.alph (S.μ y) = S.alph (S.μ w) := by
    rw [my]
    exact (everywhere_root (everywhere_piece (alph j hj) hj')).2 g hg
  rw [← ef,← eb] at lx
  rw [← ec] at lz
  refine ⟨x*y*z,S.lo.trans (power.low y w same) (S.law₁.mul
      (S.law₁.mul hx (S.lo.refl y)) hz),?_,?_,?_⟩
  · rw [S.mul,S.mul,mx,my,mz,e,e']
  · exact S.upper_shrink (S.upper_mul_game (S.upper_shrink (S.upper_mul_game ux uy) le') uz) le
  exact S.answers_mul _ j₁ (S.answers_mul _ j₂ lx ly) lz

theorem lower_step [CompactSpace W] [T2Space W] {ω : W → W} (power : S.Powers ω)
    {a : Color M} {L Z : Lower M} {d n : ℕ}
    (prev : S.servesAll a L d n) (lt : n < N)
    (hm : a.label*a.label=a.label) (he : a.upper*a.upper=a.upper) (hl : timesLower L L=L)
    (free : ∀ t ∈ Z, ∃ s, maps G s t)
    (alph : allColors Z (fun b => S.alph b.label=S.alph a.label)) :
    S.servesAll a (timesLower (timesLower L Z) L) d n := by
  obtain ⟨w,hw,hu,hv⟩ := prev
  obtain ⟨⟨_,_,flank⟩,hm',he',_⟩ := S.flanks power hm he hl hw hu hv
  exact ⟨ω w*w,hm',he',S.sandwich anti cons old power flank lt free (by rwa [hw])⟩

end Setting
end Covering
