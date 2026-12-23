import TorusFiveArborOrbitRayTriadSlots
namespace Torus.Duplex.Triad
open Digits Ovals Mix Finset
open scoped Classical
variable {a b d c r m n t p q:ℕ} [Fact q.Prime] [C₀:Scheme q]

variable {u v w:ZMod q} {x y z:B} {e h:Fin c} {l:Fin r} {i j k:Node q c r}


theorem Game.arc (L:Game i j k) (s:Site q c r) (S:site i=s) (T:site j=s)
    (Q:∀i:Node q c r,site i=s → value i=i.2.2^2)
    (R:∀i j k:Node q c r,Game i j k → site i=s → site j=s → i.2.2≠j.2.2):False:=by
  have E:=S.trans T.symm
  have D:=R i j k L S T
  have A:site k=s:=(L.slot E D).symm.trans S
  exact (L.stay E D (Q i S) (Q j T) (Q k A)).elim (R _ _ _ L.turn.turn A S) (R _ _ _ L.turn.swap A T)

theorem Game.solid (L:Game i j k) (S:site i=.outside (.solid l))
    (T:site j=.outside (.solid l)):False:=by
  apply L.arc _ S T
  · rintro ⟨t,x,u⟩ h
    have E:t=Tag.solid l:=fixed_at h
    subst t
    rfl
  rintro ⟨t,x,u⟩ ⟨s,y,v⟩ k H P Q D
  have A:t=Tag.solid l:=fixed_at P
  subst t
  have C:s=Tag.solid l:=fixed_at Q
  subst s
  change u=v at D
  subst v
  exact H.single

theorem Game.central (L:Game i j k) (S:site i=.inside e 0)
    (T:site j=.inside e 0):False:=by
  apply L.arc _ S T
  · rintro ⟨t,x,u⟩ h
    obtain ⟨A,B⟩:=central_at h
    change t=.main e at A
    subst t
    exact ite_eq_right B
  rintro ⟨t,x,u⟩ ⟨s,y,v⟩ k H P Q D
  obtain ⟨A,B⟩:=central_at P
  obtain ⟨C,E⟩:=central_at Q
  change t=.main e at A
  change s=.main e at C
  change u=v at D
  subst t s v
  have V:¬live u:=by
    intro W
    have X:x≠0:=fun F=>B ⟨F,W⟩
    have Y:y≠0:=fun F=>E ⟨F,W⟩
    exact H.ne (by rw [(bits (by decide:(0:Loom.B)≠1) x).resolve_left X,
      (bits (by decide:(0:Loom.B)≠1) y).resolve_left Y])
  exact H.paired V

theorem Game.unique (L:Game i j k) (s:Site q c r) (S:site i=s) (T:site j=s)
    (t:Tag q c r) (x:B)
    (Q:∀i:Node q c r,site i=s → i.1=t ∧ i.2.1=x)
    (V:∀u:ZMod q,value (t,x,u)=u^2):False:=by
  apply L.arc _ S T
  · rintro ⟨l,y,u⟩ h
    obtain ⟨A,B⟩:=Q _ h
    change l=t at A
    change y=x at B
    subst l y
    exact V u
  intro i j k H P R D
  obtain ⟨A,B⟩:=Q _ P
  obtain ⟨C,E⟩:=Q _ R
  exact H.ne (Prod.ext (A.trans C.symm) (Prod.ext (B.trans E.symm) D))

end Torus.Duplex.Triad
