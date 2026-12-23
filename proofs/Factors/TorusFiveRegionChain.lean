import TorusFiveRegionAlone

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p}

theorem MaximalCluster.start (d : MaximalCluster B z b F l) (odd : 2<p) (big : 20*a+12<p)
    (le : k≤l) : ∃ v : ℤ, ∃ R : Finset (ZMod p), p≤R.card+2*k ∧ DigitGroup (B.y ∘ F) k v R := by
  induction k with
  | zero =>
    refine ⟨0,univ,by simp [ZMod.card],?_⟩
    intro i _
    rw [Agree,pow_zero]
    exact Int.modEq_one
  | succ k ih =>
    obtain ⟨u,U,size,sel⟩ := ih (by omega)
    have hi := d.le
    have ample : 4*p+12<5*U.card := by omega
    obtain ⟨v,V,_,n,_,h⟩ := keep_digit ample sel (by
      intro v w S T _ _ s t _ vs wt lo no
      apply d.no_split odd le
      refine ⟨by omega,⟨F,d.toColumn,vs,?_⟩,s,t⟩
      intro i hi
      have q := wt i hi
      exact ⟨lo.trans (down q (by omega)),fun e => no (e.trans q.symm)⟩)
    exact ⟨v,V,by omega,h⟩

theorem MaximalCluster.next (d : MaximalCluster B z b F l) (odd : 2<p)
    (align : Aligned B z b F l (k+1) R) (sel : DigitGroup (B.y ∘ F) (l+k) u R)
    (hi : k+1≤a) (ample : 4*p+12<5*R.card) :
    ∃ v : ℤ, ∃ V⊆R, R.card≤V.card+2 ∧ DigitGroup (B.y ∘ F) (l+(k+1)) v V ∧
      Aligned B z b F l (k+1+1) V ∧ Alone B z F (k+1) V := by
  have keep := keep_digit ample sel (by
    intro v w S T sr tr s t large left right lo no
    rw [add_assoc] at left right no
    have q : Change B z b l (k+1) S T v w :=
      ⟨align.filled d.toCluster odd sr s left,align.filled d.toCluster odd tr t right,
        large,⟨by omega,hi,Or.inl (by decide)⟩,by rw [←add_assoc,Nat.add_sub_cancel];exact lo,no⟩
    exact d.no_change odd q)
  obtain ⟨v,V,sub,n,large,hd⟩ := keep
  have large' : 2*p+6<5*V.card := by omega
  have many : 2<V.card := by omega
  rw [add_assoc] at hd
  have q := align.filled d.toCluster odd sub many hd
  have alone := d.alone odd q large'
  exact ⟨v,V,sub,n,hd,align.advance sub alone (by omega) hi,alone⟩

theorem MaximalCluster.chain (d : MaximalCluster B z b F l) (odd : 2<p) (big : 20*a+12<p)
    (hi : k≤a) :
    ∃ v : ℤ, ∃ R : Finset (ZMod p), p≤R.card+2*(l+k) ∧ DigitGroup (B.y ∘ F) (l+k) v R ∧
      Aligned B z b F l (k+1) R ∧ ∀ j,0<j → j≤k → Alone B z F j R := by
  induction k with
  | zero =>
    obtain ⟨u,U,size,sel⟩ := d.start odd big le_rfl
    exact ⟨u,U,size,sel,d.aligned odd l U,fun _ pos neg => (pos.not_ge neg).elim⟩
  | succ k ih =>
    obtain ⟨u,U,size,sel,align,solo⟩ := ih (by omega)
    have lim := d.le
    obtain ⟨v,V,sub,n,h,g,last⟩ := d.next odd align sel hi (by omega)
    refine ⟨v,V,by omega,h,g,?_⟩
    intro j pos le
    by_cases q : j=k+1
    · exact q.symm ▸ last
    exact fun r hr => solo j pos (by omega) r (sub hr)

#print axioms MaximalCluster.chain
end Torus.Paired
