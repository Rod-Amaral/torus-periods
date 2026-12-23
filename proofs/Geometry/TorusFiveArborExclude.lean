import TorusFiveArborSignal
namespace Torus.Pencil.Fuse.Arbor
open Finset Torus.Tree Torus.Pencil.Arbor Envelope Wing
variable {i j k v w r u h l m t:K} {a b c:Letter} {M:Map'}
variable {p q:ℤ} {z:ℕ→ℤ} {d x y B:ℕ} {C:Policy 3}

theorem digit4 (D:(3:ℤ)^3∣q-p):∃r:K, q≡augment p 3 r [ZMOD (3:ℤ)^4]:=by
  obtain ⟨s,e⟩:=D
  let r:K:=(s:K)
  have E:s ≡ r.val [ZMOD 3]:=by
    rw [show (3:ℤ)=↑(3:ℕ) from rfl,←ZMod.intCast_eq_intCast_iff]
    simp [r]
  obtain ⟨v,V⟩:=Int.modEq_iff_dvd.mp E
  refine ⟨r,Int.modEq_iff_dvd.mpr ⟨v,?_⟩⟩
  unfold augment
  linarith

theorem Signal.small (S:Signal z C x) (P:Prefix 3 5 3 z)
    (F:amount 5 z q<219):amount 5 z q≤12:=by
  by_cases L:0<amount 5 z q
  · obtain ⟨y,h,E⟩:=member4 L
    have D:(3:ℤ)^3∣q-z x:=Int.modEq_iff_dvd.mp
      ((Int.modEq_iff_dvd.mpr (P x S.bound y h)).trans (E.of_dvd (pow_dvd_pow _ (by decide:3≤4))))
    obtain ⟨r,R⟩:=digit4 D
    rw [amount_congr _ _ R] at F ⊢
    by_cases nr:r=0
    · subst r
      rw [show augment (z x) 3 0=z x by simp [augment],S.counts.1] at F
      omega
    exact (S.counts.2 r nr).le
  omega

theorem no729 (H:Site 3 6 B z C) (I:Intact 3 6 5 C) (P:Prefix 3 6 4 z)
    (g:4<B):False:=by
  have E:Intact 3 6 4 C:=fun _ hx _ hd _ hn=>I _ hx _ (by omega) _ hn
  have S (i:K):∃x,Signal (child z i) (Torus.Pencil.Arbor.next 5 z C i) x:=
    signal243 (H.step P.flat i) (E.step P i) (P.down H.ok.lip i) g
  have L (i:K) (q:ℤ):amount 5 (child z i) q<219 → amount 5 (child z i) q≤12:=by
    obtain ⟨x,X⟩:=S i
    exact X.small (P.down H.ok.lip i)
  obtain ⟨x,X⟩:=S 0
  obtain ⟨r,nr,V⟩:=X.shortfall
  have U:=X.enough r nr
  have D:child z (0:K) x≡augment (child z (0:K) x) 3 0 [ZMOD (3:ℤ)^4]:=by simp [augment]
  unfold Torus.Pencil.Arbor.next at U V
  rw [I _ (put_lt _ X.bound) 4 (by decide) r nr,outside4 P.flat H.ok.lip D] at U V
  norm_num only [Nat.reduceSub,Nat.reducePow] at U V
  have R:=L 1 (augment (child z (0:K) x) 3 (0+r)) (by omega)
  have T:=L (-1) (augment (child z (0:K) x) 3 (0-r)) (by omega)
  omega

theorem noLongPrefix {A:ℕ} (a:5≤A) (H:Feasible 3 A (2*A+1) z)
    (P:Prefix 3 A (A-2) z):False:=by
  by_cases e:A=5
  · subst A
    obtain ⟨x,T⟩:=signal243 (initialSite (a:=3) (by decide:2<3) H) (bank_full _ _ _) P (by decide)
    obtain ⟨r,_,Y⟩:=T.shortfall
    exact (by decide:¬(3:ℕ)^(5-1)<72) Y
  obtain ⟨t,W⟩:=Nat.exists_eq_add_of_le (by omega:6≤A)
  rw [show A=4+t+2 by omega] at H P
  rw [show 4+t+2-2=4+t by omega] at P
  obtain ⟨w,D,S,I,V⟩:=reduceWindow (a:=4) (t:=t) (d:=4) (by decide:2<3) H P
  exact no729 S I V (by omega)

#print axioms no729
#print axioms noLongPrefix

end Torus.Pencil.Fuse.Arbor
