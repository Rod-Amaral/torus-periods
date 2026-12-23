import TorusFiveArborLockOne
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem SplitPair.crossAt {f g:ZMod 3→ℤ} (H:SplitPair 3 (b+1) f g)
    (X:∀u,f u ≡ P.val [ZMOD (3^b:ℕ)]) (Y:∀u,g u ≡ P.val [ZMOD (3^b:ℕ)])
    (N:dig 3 (3^b) (f u)≠dig 3 (3^b) (f v)):
    dig 3 (3^b) (f u)=dig 3 (3^b) (g v):=by
  obtain ⟨d,D,_,L,_,K⟩:=H
  have E:b≤d:=by
    by_contra! h
    exact L 0 (digitEq (by decide) h ((X 0).trans (Y 0).symm))
  rw [show d=b by omega] at K
  exact (K u v).resolve_left N

theorem Sheet.noThird {I:Fin t→ZMod 3→ZMod 2} (S:Sheet F I T)
    (hi:i∈T) (hj:j∈T) (hk:k∈T) (ij:i≠j) (ik:i≠k) (jk:j≠k)
    (A:∀u,F.h (i,I i u,u) ≡ P.val [ZMOD (3^b:ℕ)])
    (B:∀u,F.h (j,I j u,u) ≡ P.val [ZMOD (3^b:ℕ)])
    (C:∀u,F.h (k,I k u,u) ≡ P.val [ZMOD (3^b:ℕ)])
    (N:F.stemAt (I i u) i u≠F.stemAt (I i v) i v):False:=by
  have L:=(S.split (by decide) hi hj ij).crossAt (P:=P) A B (u:=u) (v:=v) N
  have R:=(S.split (by decide) hi hk ik).crossAt (P:=P) A C (u:=u) (v:=v) N
  have W:= (S.split (by decide) hj hk jk).separate v
  apply W
  rw [pow_succ]
  exact advance ((B v).trans (C v).symm) (L.symm.trans R)

end
end Torus.Duplex.Ridge
