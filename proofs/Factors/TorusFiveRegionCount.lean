import TorusFiveRegionBase

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {R : Finset (ZMod p)} {i j : Idx a p}

theorem Cluster.count (d : Cluster B z b F l) (odd : 2<p) (R : Finset (ZMod p)) :
    (B.band z b l R).card=(binSet a l b).card*R.card := by
  let code (i) := ((B.x i : ZMod (W a)),B.X i)
  have im : (B.band z b l R).image code=binSet a l b ×ˢ R := by
    ext ⟨x,r⟩
    constructor
    · intro h
      obtain ⟨i,hi,e⟩ := mem_image.mp h
      obtain ⟨_,bi,ri⟩ := B.in_band.mp hi
      rw [←e]
      exact mem_product.mpr ⟨(mem_bin d.le _).mpr bi,ri⟩
    intro h
    obtain ⟨hx,hr⟩ := mem_product.mp h
    obtain ⟨G,g,_⟩ := d.all x.val (mem_filter.mp hx).2
    have q := g.loc r
    have ex : (B.x (G r) : ZMod (W a))=x := by
      have m : (B.x (G r) : ZMod (W a))=↑((x.val) : ℤ) := by
        rw [ZMod.intCast_eq_intCast_iff]
        simpa only [Agree,W,Nat.cast_pow,Nat.cast_ofNat] using q
      simpa using m
    refine mem_image.mpr ⟨G r, B.in_band.mpr ⟨g.y r,(mem_bin d.le _).mp ?_,?_⟩,Prod.ext ex (g.x r)⟩
    · rw [ex];exact hx
    rw [g.x];exact hr
  have inj : Set.InjOn code (B.band z b l R) := by
    intro i hi j hj eq
    have y := (B.in_band.mp hi).1.trans (B.in_band.mp hj).1.symm
    by_contra n
    apply B.separate odd n (congrArg Prod.snd eq) y 0
    simp only [Board.col,zero_mul,sub_zero]
    exact congrArg Prod.fst eq
  rw [←card_image_of_injOn inj,im,card_product]

theorem Cluster.private_pair (d : Cluster B z b F l) (odd : 2<p)
    {P D : Point} {e : Idx a p} (hi : i∈B.band z b l R) (hj : j∈B.band z b l R)
    (li : i∈B.on P D) (lj : j∈B.on P D) (le : e∈B.on P D)
    (xy : B.X i=B.X j) (ij : i≠j) (y : B.Y e=z) : e=i ∨ e=j := by
  by_contra! no
  obtain ⟨yi,_,_,ei⟩ := d.info odd hi
  obtain ⟨yj,_,_,ej⟩ := d.info odd hj
  apply B.det odd li lj le (yj.trans yi.symm) (y.trans yi.symm) ij no.1.symm no.2.symm
  have eq : B.map i=B.map j := Prod.ext xy (by change B.high i=B.high j;rw [ei,ej,xy])
  rw [eq]
  simp [Torus.det]

theorem fiber_saturation {ι α β : Type} [DecidableEq α] [DecidableEq β]
    {U : Finset ι} {V : Finset α} {S : Finset β} (size : 2<S.card) (c : U.card=V.card*S.card)
    (X : ι → β) (Y : ι → α) (mem : ∀ i∈U, X i∈S ∧ Y i∈V)
    (priv : ∀ i∈U, ∀ j∈U, i≠j → X i=X j → Y i=Y j → ∀ e∈U, Y i=Y e → e=i ∨ e=j) :
    ∀ v∈V, ∀ r∈S, ∃! i, i∈U ∧ X i=r ∧ Y i=v := by
  let T (v) := U.filter fun i => Y i=v
  have alt (v) : Set.InjOn X (T v) ∨ (T v).card≤2 := by
    by_cases q : Set.InjOn X (T v)
    · exact Or.inl q
    unfold Set.InjOn at q
    push Not at q
    obtain ⟨i,hi,j,hj,x,ij⟩ := q
    obtain ⟨ui,vi⟩ := mem_filter.mp hi
    obtain ⟨uj,vj⟩ := mem_filter.mp hj
    right
    have sub : T v ⊆ {i,j} := by
      intro e he
      obtain ⟨ue,ve⟩ := mem_filter.mp he
      simpa only [mem_insert,mem_singleton] using priv i ui j uj ij x (vi.trans vj.symm) e ue (vi.trans ve.symm)
    exact (card_le_card sub).trans (by simp [ij])
  have sub (v) : (T v).image X ⊆ S := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hr
    exact (mem i (mem_filter.mp hi).1).1
  have le (v) (_ : v∈V) : (T v).card≤S.card := by
    rcases alt v with inj|sm
    · rw [←card_image_of_injOn inj];exact card_le_card (sub v)
    omega
  have sum : ∑ v∈V,(T v).card=∑ _v∈V,S.card := by
    rw [sum_const,smul_eq_mul,←c]
    exact (card_eq_sum_card_fiberwise (f:=Y) (s:=U) (t:=V) (fun i hi => (mem i hi).2)).symm
  intro v hv r hr
  have n := (sum_eq_sum_iff_of_le le).mp sum v hv
  have inj := (alt v).resolve_right (by omega)
  have all := eq_of_subset_of_card_le (sub v) (by rw [card_image_of_injOn inj,n])
  obtain ⟨i,hi,xi⟩ := mem_image.mp (show r∈(T v).image X by rw [all];exact hr)
  obtain ⟨ui,vi⟩ := mem_filter.mp hi
  exact ⟨i,⟨ui,xi,vi⟩,fun j hj => inj (mem_filter.mpr ⟨hj.1,hj.2.2⟩) hi (hj.2.1.trans xi.symm)⟩

#print axioms fiber_saturation
end Torus.Paired
