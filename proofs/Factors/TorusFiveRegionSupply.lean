import TorusFiveRegionArc

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p}

theorem Cluster.supply (d : Cluster B z b F l) (odd : 2<p) (h : Filled B z b l k R v)
    (big : 2*p+6<5*R.card) (beam : Beam a k u)
    (hw : Agree (l+k) (v-2^k*u*b) w) (r) :
    ∃ i, B.X i=r ∧ B.Y i=z ∧ B.high i=B.high (F r) ∧
      Agree (a+1+k) w (stripe k u (B.f i)) := by
  obtain ⟨D,s,rep⟩ := beam.exists
  let P : Point := (0,w)
  have st : stripe k u P=w := by simp [stripe,P]
  have c := d.toTrack.concentrate odd (P:=P) s big (by
    intro t ht
    obtain ⟨i,⟨hi,xi,eq⟩,_⟩ := d.fill odd h beam hw t ht
    obtain ⟨yi,_,_,e⟩ := d.info odd hi
    rw [xi] at e
    exact ⟨i,(rep.on _ _ _).mpr (by rw [st];exact eq.symm),xi,yi,e⟩)
  obtain ⟨G,g,on,_⟩ := B.dense_track odd s c.1
  refine ⟨G r,g.x r,g.y r,?_,?_⟩
  · simpa only [g.x] using c.2 _ (on r) (g.y r)
  simpa only [st] using (rep.on _ _ _).mp (on r)

theorem Cluster.exclude (d : Cluster B z b F l) (odd : 2<p) (h : Filled B z b l k S w)
    (beam : Beam a k u) (x : B.X j∈S) (y : B.Y j=z) (ej : B.high j=B.high (F (B.X j)))
    (out : ¬Agree l b (B.x j)) :
    ¬Agree (l+k) (w-2^k*u*b) (stripe k u (B.f j)) := by
  intro eq
  obtain ⟨D,_,e⟩ := beam.exists
  obtain ⟨r,hr,nr⟩ := exists_mem_ne (s:=S) (by have := h.many;omega) (B.X j)
  obtain ⟨i,⟨hi,xi,ei⟩,_⟩ := d.fill odd h beam eq (B.X j) x
  obtain ⟨q,⟨hq,xq,eq'⟩,_⟩ := d.fill odd h beam eq r hr
  have sj := (e.on B (B.f j) j).mpr (by rfl)
  have si := (e.on B (B.f j) i).mpr ei.symm
  have sq := (e.on B (B.f j) q).mpr eq'.symm
  obtain ⟨yi,bi,_,ei'⟩ := d.info odd hi
  have ij : i≠j := by rintro rfl;contradiction
  have jq : j≠q := by intro n; rw [n,xq] at nr;contradiction
  have iq : i≠q := by intro n; rw [n,xq] at xi;contradiction
  apply B.det odd si sj sq (y.trans yi.symm) ((B.in_band.mp hq).1.trans yi.symm) ij iq jq
  have e : B.map i=B.map j :=
    Prod.ext xi (show B.high i=B.high j by rw [ei',xi,ej])
  rw [e]
  simp [Torus.det]

#print axioms Cluster.supply
#print axioms Cluster.exclude
end Torus.Paired
