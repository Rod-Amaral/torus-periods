import TorusFiveArborOrbitRayHaloRings
namespace Torus.Duplex.Ridge.Halo
open Weighted Peel Mirror.Spin Strips
open Digits Ovals Finset TwoRows
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section
variable {a b d n t q:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P:ZMod (q^b)} {c f:ZMod q} {r:ZMod (2^a)}
variable [Fact q.Prime]
variable {h e R s:ℕ} {U V:Finset (ZMod q)} {X Y:ZMod q→ZMod q} {W:Finset (Fin t)}


theorem match_three {A B C:ℤ}
    (H:B ≡ A [ZMOD (2^d:ℕ)]) (K:C ≡ A [ZMOD (2^d:ℕ)])
    (N:¬B ≡ A [ZMOD (2^(d+1):ℕ)]) (M:¬C ≡ A [ZMOD (2^(d+1):ℕ)]):
    B ≡ C [ZMOD (2^(d+1):ℕ)]:=by
  have P:dig 2 (2^d) B≠dig 2 (2^d) A:=fun e=>N (by rw [pow_succ];exact advance H e)
  have Q:dig 2 (2^d) C≠dig 2 (2^d) A:=fun e=>M (by rw [pow_succ];exact advance K e)
  rw [pow_succ]
  exact advance (H.trans K.symm) ((by decide:∀r s t:ZMod 2,r≠t→s≠t→ r = s) _ _ _ P Q)

theorem Cluster.signal (Z:Cluster F x y P i j R h n s U) (E:i≠j) (D:d<a-s)
    (H:F.h (i,x,u) ≡ F.h (j,y,u) [ZMOD (2^d:ℕ)]):
    F.h (j,x,0) ≡ F.h (j,y,u) [ZMOD (2^(d+1):ℕ)]:=by
  have C:=Z.toSingle.right Z.member
  have N:¬F.h (j,x,0) ≡ F.h (j,y,u) [ZMOD (q^b:ℕ)]:=
    fun L=>Z.toSingle.out E 0 (L.trans (C u))
  have A:=(Z.toCheap.paired u).symm
  have W (e:ℕ) (T:F.h (i,y,u) ≡ F.h (j,y,u) [ZMOD (2^e:ℕ)]):
      F.h (j,x,0) ≡ F.h (j,y,u) [ZMOD (2^e:ℕ)]:=by
    by_contra G
    have xy:=Z.xy
    exact (F.ok (j,y,u) (i,y,u) (j,x,0) (by simp [Ne.symm E]) (by simp [xy.symm])
      (by simp [E]) (chase T G) (chase ((Z.other u).trans (C u).symm) N)).2.1 rfl
  have L:=W d ((baseEq D.le A).trans H)
  by_contra M
  have B:¬F.h (i,x,u) ≡ F.h (j,y,u) [ZMOD (2^(d+1):ℕ)]:=
    fun G=>M (W _ ((baseEq D A).trans G))
  have xy:=Z.xy
  have K:=match_three H L B M
  exact (F.ok (i,x,u) (j,x,0) (j,y,u) (by simp [E]) (by simp [E]) (by simp [xy])
    (chase K.symm (fun e=>B e.symm))
    (flip (chase ((C u).trans (Z.here u).symm)
      (fun e=>N (e.trans ((Z.here u).trans (C u).symm)))))).2.2 rfl

end
end Torus.Duplex.Ridge.Halo
