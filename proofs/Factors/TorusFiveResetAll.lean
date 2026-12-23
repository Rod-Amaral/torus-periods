import TorusFiveResetParcel
import TorusFiveResetPack

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p} {d m : ℕ}
    {D : Point} {t : ZMod p}

theorem Parcel.hit (d : Parcel B z k l b v R) (odd : 2<p) (beam : Beam a k u)
    (rep : Represents a k u D) (hj : j∈B.targets z t D k l u b v) {r} (hr : r∈R) :
    ∃ i∈B.on (B.f j) D, B.Y i=z ∧ B.X i=r ∧ Agree l b (B.x i) := by
  obtain ⟨F,f⟩ := d.group
  obtain ⟨i,⟨hi,xi,e⟩,_⟩ := f.fill odd d.same beam (mem_filter.mp hj).2.2 r hr
  obtain ⟨yi,bi,_⟩ := B.in_band.mp hi
  exact ⟨i,(rep.on _ _ _).mpr e.symm,yi,xi,bi⟩

theorem Parcel.disjoint (d : Parcel B z k l b v R) (q : Parcel B z k m c w S)
    (odd : 2<p) (beam : Beam a k u) (s : short a D) (rep : Represents a k u D)
    (le : l≤m) (no : ¬Agree l b c) :
    Disjoint (B.targets z t D k l u b v) (B.targets z t D k m u c w) := by
  have large := d.most
  have many := q.most
  have size := card_le_univ (R∪S)
  rw [ZMod.card] at size
  have := card_union_add_card_inter R S
  obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0<(R∩S).card)
  apply disjoint_left.mpr
  intro j hj gj
  obtain ⟨i,si,yi,xi,bi⟩ := d.hit odd beam rep hj (mem_inter.mp hr).1
  obtain ⟨e,se,ye,xe,ce⟩ := q.hit odd beam rep gj (mem_inter.mp hr).2
  have eq := inject (B.paired odd _ s) (mem_filter.mp hj).2.1.1 si se
    (xi.trans xe.symm) (yi.trans ye.symm)
  rw [eq] at bi
  exact no (bi.trans (down ce le).symm)

theorem Stage.all_dense (stage : Stage B z k) (large : 19≤p) (hi : k+1≤a)
    (beam : Beam a (k+1) u) (s : short a D) (rep : Represents a (k+1) u D)
    (yj : B.Y j=z) : B.dense z (B.f j) D := by
  have odd : 2<p := by omega
  let t := B.X j
  let U := B.cross z t
  let V := U.filter fun i => B.dense z (B.f i) D
  have pick (i : Idx a p) : ∃ l v R, i∈U → Parcel B z (k+1) l (B.x i) v R := by
    by_cases q : i∈U
    · obtain ⟨F,f,_⟩ := B.column odd i
      rw [(B.in_cross.mp q).2] at f
      obtain ⟨l,d⟩ := f.maximal
      obtain ⟨v,R,same,big,most⟩ := d.renew stage large hi
      exact ⟨l,v,R,fun _ => ⟨⟨F,d.toCluster⟩,same,big,most⟩⟩
    exact ⟨0,0,∅,fun e => (q e).elim⟩
  choose L v R ok using pick
  let T (i) := B.targets z t D (k+1) (L i) u (B.x i) (v i)
  have size : U.card≤V.card := by
    apply pack B.x L T
    · intro i _ q hq
      obtain ⟨mem,full,_⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨mem,full⟩
    · exact fun i hi => (ok i hi).capacity odd beam s rep t
    exact fun i hi j hj le no => (ok i hi).disjoint (ok j hj) odd beam s rep le no
  have eq : V=U := eq_of_subset_of_card_le (filter_subset _ _) size
  have mem : j∈V := by rw [eq];exact B.in_cross.mpr ⟨rfl,yj⟩
  exact (mem_filter.mp mem).2

#print axioms Stage.all_dense
end Torus.Paired
