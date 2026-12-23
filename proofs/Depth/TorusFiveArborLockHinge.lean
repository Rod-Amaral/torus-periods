import TorusFiveArborLockThird
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t h:ℕ} {u v w:ZMod 3} {x y:ZMod 2}
variable {F:Board 3 a (b+1) t} {T:Finset (Fin t)} {i j k l:Fin t}
variable {P Q:ZMod (3^b)} {s:ZMod (2^a)} {c:ZMod 3}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


structure Board.Hinge (F:Board 3 a (b+1) t) (i j k:Fin t) (x y:ZMod 2) (P:ZMod (3^b)):Prop where
  xy : x≠y
  X : F.Here i x b P.val
  Y : F.Here j y b P.val
  A : F.Away i y b P.val
  B : F.Away j x b P.val
  K : F.Here k x b P.val
  L : F.Here k y b P.val
  M : F.Moves i x b

theorem Board.Hinge.ij (C:F.Hinge i j k x y P):i≠j:=fun e=>C.A 0 (e.symm ▸ C.Y _)
theorem Board.Hinge.ik (C:F.Hinge i j k x y P):i≠k:=fun e=>C.A 0 (e.symm ▸ C.L _)
theorem Board.Hinge.jk (C:F.Hinge i j k x y P):j≠k:=fun e=>C.B 0 (e.symm ▸ C.K _)

theorem Board.Hinge.flat (C:F.Hinge i j k x y P) (H:F.Sync T d)
    (big:3≤T.card) (lt:d<a) (hi:i∈T) (hj:j∈T) (hk:k∈T) (u:ZMod 3):
    ∀w,F.bit d i u=F.bit d i w ∧ F.bit d i u=F.bit d j w:=by
  have X:=H.fixBeside big lt (by decide) hi hk C.ik C.xy C.X C.A C.K C.L u
  have Y:=H.fixBeside big lt (by decide) hj hk C.jk C.xy.symm C.Y C.B C.L C.K u
  suffices E:F.bit d i u=F.bit d j u from fun w=>⟨X w,E.trans (Y w)⟩
  by_contra Z
  let s:=x-F.bit d i u
  let I:=fun l w=>s+F.bit d l w
  have U (w):I i w=x:=by unfold I;rw [←X w];exact sub_add_cancel _ _
  have V (w):I j w=y:=by
    have V:s=y-F.bit d j u:=by
      by_contra G;exact Z ((switch x y _ _ C.xy).mp G)
    unfold I
    rw [←Y w,V,sub_add_cancel]
  have R (w):F.h (k,I k w,w) ≡ P.val [ZMOD (3^b:ℕ)]:=by
    rcases (by decide:∀r s t:ZMod 2,s≠t → r=s ∨ r=t) (I k w) x y C.xy with e|e
    · rw [e];exact C.K _
    rw [e];exact C.L _
  obtain ⟨v,w,N⟩:=C.M
  have S:Sheet F I T:=H.sheet big lt s
  exact S.noThird (P:=P) (u:=v) (v:=w) hi hj hk C.ij C.ik C.jk
    (fun z=>by rw [U];exact C.X _) (fun z=>by rw [V];exact C.Y _) R
    (by rw [U,U];exact N)

end
end Torus.Duplex.Ridge
