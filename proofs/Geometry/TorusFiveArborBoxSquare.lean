import TorusFiveArborBoxAtlas
namespace Torus.Projection
open Finset Torus.Shear
open scoped Classical
variable {p a d b k r n m : ℕ} {ι:Type} {f:ι→Point} {V:Finset ι}

namespace Box
variable {C:ℕ→Type} {S:Finset ℕ} {R:(∀p,C p)→Finset ι} {L:ℕ→ι→ℕ}
variable {q:ℕ} {c g h j:∀p,C p} {x y z w:ι}
open Function

variable (H:Atlas S R L)
include H

theorem Atlas.corner (P:p∈S) (Q:q∈S) (M:Move p g h) (N:Move q g c)
    (X:x∈R g) (Y:y∈R h) (Z:z∈R c)
    (U:L p y=L p x) (V:L q z=L q x) (D:L q y≠L q x):L p z=L p x:=by
  obtain ⟨d,E⟩:=H.switch q Q (g q) (c q) (L q x)
  have J:y∈R (update h q d):=by
    have ne:q≠p:=by rintro rfl;exact D U
    rwa [E,ite_eq_right D,M _ ne,update_eq_self]
  obtain ⟨w,W,A⟩:=H.reach P (M.symm.both q d) J
  have B:=A.trans U
  rw [E,N.toUpdate,update_eq_self] at W
  split at W
  · have K:w=z:=H.unique q Q c W Z (Eq.trans (by assumption) V.symm)
    rwa [←K]
  have K:w=x:=H.unique p P g W X B
  exact False.elim (by subst w;contradiction)

theorem Atlas.square (P:p∈S) (Q:q∈S) (M:Move p g h) (N:Move q g c)
    (A:Move q h j) (B:Move p c j)
    (X:x∈R g) (Y:y∈R h) (Z:z∈R c) (W:w∈R j)
    (U:L p y=L p x) (V:L q z=L q x) (T:L p w=L p z):L q w=L q y:=by
  by_cases D:L p z=L p x
  · obtain ⟨v,F,K⟩:=H.reach Q A Y
    have G:L p v=L p y:=by
      by_cases E:L q y=L q x
      · by_contra Bad
        obtain ⟨r,Rr,Er⟩:=H.reach P B.symm F
        have Rq:=H.corner Q P A.symm B.symm F Y Rr K.symm Er (Ne.symm Bad)
        have rr:r=z:=H.unique q Q c Rr Z (by rw [Rq,K,E,V])
        exact Bad (by rw [←Er,rr,D,U])
      exact H.corner P Q M.symm A Y X F U.symm K (Ne.symm E)
    have :w=v:=H.unique p P j W F (by rw [T,D,G,U])
    rwa [this]
  have E:=H.corner Q P N M X Z Y V U D
  have F:=H.corner Q P N.symm B Z X W V.symm T (Ne.symm D)
  exact F.trans (V.trans E.symm)

#print axioms Atlas.square

end Box

end Torus.Projection
