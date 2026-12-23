import TorusFivePairedTwins
import TorusFivePairedTransport

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u : ℤ} {t : ZMod p}

theorem Column.choose_track (g : Column B z c G) (h : Range a p)
    {I J : ZMod p → Idx a p} (i : Track B z I) (j : Track B z J)
    (n : B.high (G t)≠B.high (I t))
    (two : ∀ s,s∉B.bad z c → I s=G s ∨ J s=G s) :
    ∀ s, B.high (G s)=B.high (J s) := by
  let S := univ.filter fun s => I s=G s
  let T := univ.filter fun s => J s=G s
  have big : p≤(S∪T).card+4 := by
    apply cover_size B h z c c
    intro s good _
    rcases two s good with e|e
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  have sm : S.card ≤ 2 := by
    by_contra! e
    exact n (g.toTrack.interp i h.odd e
      (fun s hs => congrArg B.high (mem_filter.mp hs).2.symm) t)
  have many : 2<T.card := by have := card_union_le S T;have := h.large;omega
  exact g.toTrack.interp j h.odd many fun s hs => congrArg B.high (mem_filter.mp hs).2.symm

theorem Flat.trace (base : Flat B z t (a+k)) (h : Range a p) (beam : Beam a k u)
    (f : Column B z b F) :
    ∃ I, Track B z I ∧ I t=F t ∧ ∀ (E : ZMod p → Idx a p), Track B z E → ∀ r,
      Agree (a+1+k) (stripe k u (B.f (F t))) (stripe k u (B.f (E r))) → I r=E r := by
  obtain ⟨D,d,e⟩ := beam.exists
  have full := base.full h beam d e (B.in_cross.mpr ⟨f.x t,f.y t⟩)
  obtain ⟨I,i,_,uniq⟩ := B.dense_track h.odd d full
  refine ⟨I,i,?_,?_⟩
  · simpa only [f.x] using uniq (F t) ((e.on _ _ _).mpr (by rfl)) (f.y t)
  intro E w r eq
  simpa only [w.x] using uniq (E r) ((e.on _ _ _).mpr eq) (w.y r)

theorem Flat.stay (base : Flat B z t (a+k)) (h : Range a p) (beam : Beam a k u)
    (f : Column B z b F) (g : Column B z c G) (clean : t∉B.bad z b)
    {r} (good : r∉B.bad z b)
    (eq : Agree (a+1+k) (stripe k u (B.f (G t))) (stripe k u (B.f (F r)))) :
    Agree (a+1) b c := by
  by_contra n
  have near := (base.stripe_eq f u r good).trans (down eq (show a+k≤a+1+k by omega)).symm
  have twin := (base.twins h beam f g n near).1
  obtain ⟨I,i,it,ui⟩ := base.trace h beam f
  obtain ⟨J,j,_,uj⟩ := base.trace h beam g
  have diff : B.high (G t)≠B.high (I t) := by
    rw [it]
    exact fun e => clean (f.bad g twin n e.symm)
  have high := g.choose_track h i j diff (by
    intro s hs
    have q := base.stripe_eq g u s hs
    have no := base.apart h beam f g n
    rw [show a+1+k=a+k+1 by omega] at no
    rcases same_side (near.trans q) near no with one|two
    · exact Or.inl (ui G g.toTrack s (by rw [show a+1+k=a+k+1 by omega];exact one))
    exact Or.inr (uj G g.toTrack s (by rw [show a+1+k=a+k+1 by omega];exact two)))
  have v := high r
  rw [uj F f.toTrack r eq] at v
  exact good (f.bad g twin n v.symm)

#print axioms Flat.stay
end Torus.Paired
