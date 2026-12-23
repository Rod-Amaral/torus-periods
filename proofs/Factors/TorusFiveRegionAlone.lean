import TorusFiveRegionAlign

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p}

def Alone (B : Board a p) (z : ZMod p) (F : ZMod p → Idx a p) (k : ℕ)
    (R : Finset (ZMod p)) :=
  ∀ r∈R, ∀ i, B.X i=r → B.Y i=z → ∀ u, Beam a k u →
    Agree (a+1+k) (stripe k u (B.f (F r))) (stripe k u (B.f i)) → F r=i

theorem Cluster.alone (d : Cluster B z b F l) (odd : 2<p) (h : Filled B z b l k R v)
    (big : 2*p+6<5*R.card) : Alone B z F k R := by
  intro r hr j x y u beam eq
  have fi : F r∈B.band z b l R := B.in_band.mpr ⟨d.y _,(down (d.loc _) d.le).symm,by rwa [d.x]⟩
  have hw := h.line u fi
  obtain ⟨D,s,rep⟩ := beam.exists
  let P := B.f (F r)
  have c := d.toTrack.concentrate odd (P:=P) s big (by
    intro t ht
    obtain ⟨i,⟨hi,xi,e⟩,_⟩ := d.fill odd h beam hw t ht
    obtain ⟨yi,_,_,ei⟩ := d.info odd hi
    rw [xi] at ei
    exact ⟨i,(rep.on _ _ _).mpr e.symm,xi,yi,ei⟩)
  exact inject (B.paired odd P s) c.1.1 ((rep.on _ _ _).mpr (by rfl))
    ((rep.on _ _ _).mpr eq) ((d.x r).trans x.symm) ((d.y r).trans y.symm)

theorem Aligned.advance (align : Aligned B z b F l k R) (sub : S⊆R) (solo : Alone B z F k S)
    (pos : 0<k) (hi : k≤a) : Aligned B z b F l (k+1) S := by
  intro i e j hj x n
  obtain ⟨yi,bi,ri⟩ := B.in_band.mp e
  have eq := align i (B.in_band.mpr ⟨yi,bi,sub ri⟩) j hj x n
  by_contra ng
  obtain ⟨u,beam,s⟩ := beam_at hj (Int.modEq_iff_dvd.mp x) (mt Int.modEq_iff_dvd.mpr n)
    hi pos (Int.modEq_iff_dvd.mp eq) (fun h => ng (Int.modEq_iff_dvd.mpr h.2))
  have a := solo _ ri i rfl yi u beam ((stripe_iff _ _ _).mpr s)
  rw [a] at n
  exact n (by rfl)

theorem Column.isolated (f : Column B z b F) (odd : 2<p) (pos : 0<a)
    {r : ZMod p} (alone : ∀ k, 0<k → k≤a → ∀ i, B.X i=r → B.Y i=z →
      ∀ u, Beam a k u →
        Agree (a+1+k) (stripe k u (B.f (F r))) (stripe k u (B.f i)) → F r=i) :
    (B.cross z r).card≤1 := by
  have one (i) (hi : i∈B.cross z r) : F r=i := by
    obtain ⟨x,y⟩ := B.in_cross.mp hi
    by_cases q : Agree (a+1) (B.x (F r)) (B.x i)
    · simpa only [x] using f.same_x odd y (by rw [x];exact q)
    obtain ⟨j,hj,dx,nx⟩ := first_diff q
    have dy := B.lip odd ((f.x r).trans x.symm) ((f.y r).trans y.symm) (by omega) dx
    obtain ⟨k,u,beam,eq⟩ := beam_exists pos hj (Int.modEq_iff_dvd.mp dx)
      (mt Int.modEq_iff_dvd.mpr nx) (Int.modEq_iff_dvd.mp dy)
    exact alone k beam.1 beam.2.1 i x y u beam ((stripe_iff _ _ _).mpr eq)
  exact card_le_one.mpr fun i hi j hj => (one i hi).symm.trans (one j hj)

#print axioms Cluster.alone
#print axioms Aligned.advance
#print axioms Column.isolated
end Torus.Paired
