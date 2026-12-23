import TorusFiveArborOrbitRayPrismMark
namespace Torus.Duplex.Reflection
open Digits Ovals Mix Finset
open scoped Classical
noncomputable section
variable {q:ℕ} [Fact q.Prime]
local notation "K" => ZMod q
variable {a b d e f g h r s t u v w x y z:ZMod q}


abbrev Root:=Bool×Bool

def sign (q:ℕ) (u:Bool):ZMod q:=if u then 1 else -1

def center (q:ℕ) (c:Root):Vec q:=
  if c.1 then (1,sign q c.2,0) else (1,0,sign q c.2)

def scale (r:K) (P:Vec q):Vec q:=(r*P.1,r*P.2.1,r*P.2.2)

theorem scale_mass (r:K) (P:Vec q):mass (scale r P)=r^2*mass P:=by
  simp only [mass,scale];ring

theorem pair_mass (c:Root):mass (center q c)=2:=by
  rcases c with ⟨i,j⟩
  cases i <;> cases j <;> simp [mass,center,sign] <;> ring

theorem double_mass (r s:K) (i j:Root) (N:i≠j):
    mass (blend r s (center q i) (center q j))=2*(r^2+s^2) ∨
    mass (blend r s (center q i) (center q j))=2*(r^2+r*s+s^2):=by
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  cases i <;> cases j <;> cases u <;> cases v <;>
    simp [mass,blend,center,sign] at N ⊢ <;> first | left;ring1 | right;ring1

theorem no_pair (G:Good q) {i j:Root} (N:i≠j)
    (E:mass (blend r s (center q i) (center q j))=0):r=0 ∧ s=0:=by
  have K₂:=twice_nonzero (by have :=G.big;omega:2<q)
  rcases double_mass r s i j N with H|H
  · have V:=(mul_eq_zero.mp (H.symm.trans E)).resolve_left K₂
    exact dry G.one (by linear_combination V)
  have V:=(mul_eq_zero.mp (H.symm.trans E)).resolve_left K₂
  obtain ⟨A,B⟩:=dry G.three (x:=2*r+s) (y:=s) (by linear_combination 4*V)
  exact ⟨(mul_eq_zero.mp (show 2*r=0 by linear_combination A-B)).resolve_left K₂,B⟩

end
end Torus.Duplex.Reflection
