import TorusFiveArborLockFence
namespace Torus.Duplex.Ridge
open Digits Ovals Finset TwoRows
variable {a b d n t q h:ℕ} {u v w:ZMod q} {x y:ZMod 2}
variable {F:Board q a b t} {T:Finset (Fin t)} {i j k l:Fin t}
variable [Fact q.Prime] {P:ℤ}
open Fair (dig baseEq digitEq advance switch)
open scoped Classical
noncomputable section


theorem Board.Sync.fixBeside (H:F.Sync T d) (big:3≤T.card) (lt:d<a) (odd:2<q)
    (hi:i∈T) (hk:k∈T) (ne:i≠k) (xy:x≠y)
    (X:F.Here i x h P) (V:F.Away i y h P) (K:F.Here k x h P) (L:F.Here k y h P)
    (u:ZMod q):∀w,F.bit d i u=F.bit d i w:=by
  by_cases E:F.bit d i u=F.bit d k u
  · exact H.bridge big lt odd hi hk ne xy X V K E
  exact H.against big lt odd hi hk ne xy X L V E

theorem Board.Contact.free (C:F.Contact i j x y h P) (odd:2<q)
    (ik:i≠k) (jk:j≠k) (K:F.Here k x h P) (L:F.Here k y h P):
    ∃v,∀u,F.S (i,x,u)≠F.S (k,x,v):=by
  by_contra! R
  let T:Finset (Fin t):={i,j,k}
  have big:3≤T.card:=by simp [T,C.ne,ik,jk]
  have hi:i∈T:=by simp [T]
  have hj:j∈T:=by simp [T]
  have hk:k∈T:=by simp [T]
  have sync (d:ℕ) (h:d≤a):F.Sync T d:=by
    induction d with
    | zero=>intro m _ n _;simp [Int.ModEq]
    | succ d ih=>
      have H:=ih (by omega)
      have I:=C.locked odd H big h hi hj
      have J:=H.fixBeside big h odd hi hk ik C.xy C.X C.A K L 0
      have B (v):F.bit d i 0=F.bit d k v:=by
        obtain ⟨u,E⟩:=R v
        have G:=digitEq (by decide:0<2) h ((ZMod.intCast_eq_intCast_iff _ _ _).mp E)
        rw [H.matching big h (i,x,u) hi,H.matching big h (k,x,v) hk] at G
        exact (J u).trans G
      have Q (m:Ix q t) (hm:m.1∈T):dig 2 (2^d) (F.h m)=F.bit d i 0:=by
        rw [H.matching big h m hm]
        simp only [T,mem_insert,mem_singleton] at hm
        rcases hm with e|e|e
        · rw [e,←J]
        · rw [e,←I,←J]
        rw [e,←B]
      intro m hm n hn
      rw [pow_succ]
      exact advance (H m hm n hn) ((Q _ hm).trans (Q _ hn).symm)
  exact C.ne (F.bin_inj C.xy 0 ((ZMod.intCast_eq_intCast_iff _ _ _).mpr
    (sync a le_rfl (i,x,0) hi (j,x,0) hj)))

theorem Board.meeting (F:Board q a b t) (xy:x≠y)
    (matchAt:F.E (i,x,u)=F.E (j,y,u))
    (other:F.E (i,x,v)≠F.E (i,x,u)):F.S (i,x,u)≠F.S (i,x,v):=by
  intro S
  have E:F.h (j,y,u) ≡ F.h (i,x,u) [ZMOD (q^b:ℕ)]:=(ZMod.intCast_eq_intCast_iff _ _ _).mp matchAt.symm
  have N:¬F.h (i,x,v) ≡ F.h (i,x,u) [ZMOD (q^b:ℕ)]:=fun e=>other
    ((ZMod.intCast_eq_intCast_iff _ _ _).mpr e)
  have uv:u≠v:=by rintro rfl;exact other rfl
  exact (F.ok (i,x,u) (j,y,u) (i,x,v) (by simp [xy]) (by simp [uv]) (by simp [xy.symm])
    (Fair.turned S) (chase E N)).2.1 rfl

end
end Torus.Duplex.Ridge
