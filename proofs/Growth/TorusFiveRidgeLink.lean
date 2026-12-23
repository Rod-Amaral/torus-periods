import TorusFiveRidgeBit
namespace Torus.Duplex.Ridge
open Digits Ovals Finset
variable {a b d m n k p q t j r l:ℕ} {u v w:ZMod q} {x y:ZMod 2}

variable {F:Board q a b t} {T:Finset (Fin t)} {i j k:Fin t}

open Fair (switch)
variable [Fact q.Prime]

theorem Board.Sync.conflict (hs:F.Sync T d) (odd:2<q) (big:3≤T.card) (lt:d<a)
    (ik:i≠k) (hi:i∈T) (hk:k∈T) (ax:F.Solid (i,x)) (cy:F.Solid (k,y))
    (eq:F.e (i,x)=F.e (k,y)) (same:∀ u v,x-F.bit d i u = y-F.bit d k v) : False := by
  let g (l:Bool × ZMod q) : Ix q t := if l.1 then (i,x,l.2) else (k,y,l.2)
  have ig : Function.Injective g := by
    rintro ⟨r,u⟩ ⟨s,v⟩ h
    cases r <;> cases s <;> simp [g,ik,Ne.symm ik] at h ⊢ <;> exact h
  have E (l) : F.E (g l)=F.e (k,y) := by
    unfold g
    split
    · exact (ax _).trans eq
    exact cy _
  have K (l) : F.tag d (g l) = x-F.bit d i 0 := by
    unfold g
    split
    · exact (same _ 0).trans (same 0 0).symm
    exact (same 0 _).symm
  have mem (l) : (g l).1 ∈ T := by unfold g;split <;> assumption
  have L (l j m) : (g l).1=(g j).1 ∨ (g l).1=(g m).1 ∨ (g j).1=(g m).1 := by
    unfold g
    split <;> split <;> split <;> simp
  have H := cap_size odd (fun l => F.tiny (g l)) (by
    intro l j m lj lm jm M
    exact forbid (ig.ne lj) (ig.ne lm) (ig.ne jm) (L l j m)
      (hs.section big lt _ _ _ (mem l) (mem j) (mem m) ((K l).trans (K j).symm) ((K l).trans (K m).symm))
      ((E j).trans (E l).symm) ((E m).trans (E l).symm) M)
  simp only [Fintype.card_prod,Fintype.card_bool,ZMod.card] at H
  omega

theorem Board.Sync.link (hs:F.Sync T d) (odd:2<q) (big:3≤T.card) (lt:d<a)
    (xy:x≠y) (ik:i≠k) (hi:i∈T) (hk:k∈T) (ax:F.Solid (i,x)) (ay:F.Solid (i,y))
    (cx:F.Solid (k,x)) (cy:F.Solid (k,y)) (eq:F.e (i,x)=F.e (k,y)) (u:ZMod q) :
    F.bit d i u=F.bit d k u := by
  apply (switch x y _ _ xy).mp
  intro e
  have A : F.e (i,y)≠F.e (i,x) := fun h => ik (unique odd ay cy (h.trans eq))
  have C : F.e (k,x)≠F.e (k,y) := fun h => ik (unique odd ax cx (eq.trans h.symm))
  have L := hs.follow big lt xy ik hi hk ax cy ay (near eq A) e
  have R := hs.follow big lt xy.symm ik.symm hk hi cy ax cx (near eq.symm C) e.symm
  exact hs.conflict odd big lt ik hi hk ax cy eq (fun v w => by rw [←L v,←R w,e])

#print axioms Board.Sync.link
end Torus.Duplex.Ridge
