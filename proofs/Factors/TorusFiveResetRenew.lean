import TorusFiveResetRestore

namespace Torus.Paired
open Finset Tall Shear
open scoped Classical
variable {a p k l : ℕ} [Fact p.Prime] {B : Board a p} {z : ZMod p}
    {F G : ZMod p → Idx a p} {b c : ℤ}

variable {u v w : ℤ} {R S : Finset (ZMod p)} {i j : Idx a p} {d m : ℕ}

omit [Fact p.Prime] in
theorem keep_ceil {y : ZMod p → ℤ} (size : 2*p+6<5*((R.card+1)/2)) (same : DigitGroup y k u R)
    (no : ∀ (v w : ℤ) (S T : Finset (ZMod p)), S ⊆ R → T ⊆ R →
      2<S.card → 2<T.card → 2*p+6<5*S.card →
      DigitGroup y (k+1) v S → DigitGroup y (k+1) w T →
      Agree k v w → ¬Agree (k+1) v w → False) :
    ∃ v : ℤ, ∃ V ⊆ R, R.card≤V.card+2 ∧ 4*p+12<10*V.card ∧ DigitGroup y (k+1) v V := by
  let S := R.filter fun r => Agree (k+1) u (y r)
  let T := R.filter fun r => ¬Agree (k+1) u (y r)
  have card : S.card+T.card=R.card := card_filter_add_card_filter_not ..
  have left : DigitGroup y (k+1) u S := fun _ h => (mem_filter.mp h).2
  have right : DigitGroup y (k+1) (u+2^k) T := by
    intro r hr
    obtain ⟨hr,n⟩ := mem_filter.mp hr
    exact (flip (same r hr) n).symm
  have lo : Agree k u (u+2^k) := by rw [Agree,Int.modEq_iff_dvd,add_sub_cancel_left]
  have hi : ¬Agree (k+1) u (u+2^k) := by
    rw [Agree,Int.modEq_iff_dvd,add_sub_cancel_left,pow_succ]
    intro d
    have e := Int.le_of_dvd (show 0<(2:ℤ)^k by positivity) d
    have : 0<(2:ℤ)^k := by positivity
    omega
  by_cases le : T.card≤S.card
  · have sl : (R.card+1)/2≤S.card := by omega
    have t : T.card≤2 := by
      by_contra! h
      exact no _ _ S T (filter_subset _ _) (filter_subset _ _) (by omega) h (by omega) left right lo hi
    exact ⟨_,S,filter_subset _ _,by omega,by omega,left⟩
  have tl : (R.card+1)/2≤T.card := by omega
  have t : S.card≤2 := by
    by_contra! h
    exact no _ _ T S (filter_subset _ _) (filter_subset _ _) (by omega) h (by omega)
      right left lo.symm (fun e => hi e.symm)
  exact ⟨_,T,filter_subset _ _,by omega,by omega,right⟩

theorem MaximalCluster.renew (d : MaximalCluster B z b F l) (stage : Stage B z k)
    (large : 19≤p) (hi : k+1≤a) :
    ∃ (v : ℤ) (R : Finset (ZMod p)), Filled B z b l (k+1) R v ∧
      2*p+6<5*R.card ∧ p<2*R.card := by
  have odd : 2<p := by omega
  obtain ⟨u,U,size,sel⟩ := d.reset stage (by omega) (by omega)
  have align := stage.aligned odd (by omega) d.toColumn l
  have use : Aligned B z b F l (k+1) U := by
    intro i hi
    obtain ⟨q,e,_⟩ := B.in_band.mp hi
    exact align i (B.in_band.mpr ⟨q,e,mem_univ _⟩)
  obtain ⟨j,hj⟩ := (Tree.prime p).odd_of_ne_two (by omega)
  have low : 9≤j := by omega
  have room : j≤(U.card+1)/2 := by omega
  have keep := keep_ceil (y:=B.y ∘ F) (R:=U) (by omega : 2*p+6<5*((U.card+1)/2)) sel (by
    intro v w S T sr tr s t large left right lo no
    rw [add_assoc] at left right no
    have q : Change B z b l (k+1) S T v w :=
      ⟨use.filled d.toCluster odd sr s left,use.filled d.toCluster odd tr t right,
        large,⟨by omega,hi,Or.inl (by decide)⟩,by rw [←add_assoc,Nat.add_sub_cancel];exact lo,no⟩
    exact d.no_change odd q)
  obtain ⟨v,V,sub,n,lg,hd⟩ := keep
  rw [add_assoc] at hd
  exact ⟨v,V,use.filled d.toCluster odd sub (by omega) hd,by omega,by omega⟩

#print axioms MaximalCluster.renew
end Torus.Paired
